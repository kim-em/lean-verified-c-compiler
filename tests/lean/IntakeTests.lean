/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Elab.Decl
import LeanCFrontend.Elab.Dump
import LeanCFrontend.Check.Checker
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.Names
import VerifiedCCSpec.Frontend.Bounds
import VerifiedCCSpec.Frontend.Typed
import VerifiedCCSpec.Frontend.Scoped
import Lean.Elab.Tactic

/-! Unit tests for the first-slice intake (`VerifiedCC.Frontend.Slice`),
checked at build time on programs elaborated by `lean-c-frontend` from
preprocessed text (no external preprocessor, so no headers).

* `__int128` and `unsigned __int128` (frontend `IntKind.int128`,
  `.uint128`) are outside the slice, also as a global whose initialiser
  flattens to two 8-byte items, which `DataItem.inSlice` allows.
* The frontend's defined-bit mask (`--emit=data`, `Elab.staticData`): in
  the slice every byte of an initialised object is defined, so the flat
  items alone give its initial bytes (`VerifiedCC.C.initBytes`). -/

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice

/-- Elaborate preprocessed text, or `none` if the frontend reports an error. -/
private def elab? (src : String) : Option Ast.Program :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- `elab?` with Clang's elementwise builtins accepted. -/
private def elabEw? (src : String) : Option Ast.Program :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate { elementwiseBuiltins := true } sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- The rejection identifiers of `check`, or `none` if elaboration failed. -/
private def ids? (src : String) : Option (List String) :=
  (elab? src).map fun p => (check p).toList.map (·.id)

/-- The rejection identifiers of `checkAt floats`. -/
private def idsAt? (floats : Bool) (src : String) : Option (List String) :=
  (elab? src).map fun p => (checkAt floats p).toList.map (·.id)

/-- The `defined` masks of `--emit=data`, one per initialised object. -/
private def masks? (src : String) : Option (List String) :=
  (elab? src).bind fun p => (Elab.staticData {} p).toOption.map fun d =>
    (d.splitOn "\n").filterMap fun l =>
      if l.startsWith "  defined " then some (l.drop 10).toString else none

private def allDefined (m : String) : Bool := m.length % 2 == 0 && m.all (· == 'f')

/-- Rejected, and only for types outside the slice. -/
private def onlyType (src : String) : Bool :=
  match ids? src with
  | some ids => !ids.isEmpty && ids.all (· == "slice.type")
  | none => false

-- `__int128` is outside the slice: as a global with an initialiser (the
-- rejection names the type, not the flattened items), without one, as a
-- local, a parameter and a result.
#guard onlyType "__int128 g = 1;"
#guard onlyType "unsigned __int128 g;"
#guard (ids? "__int128_t g; __uint128_t h; int f(void) { return (int)g + (int)h; }").map
  (fun ids => ids.contains "slice.type" && ids.contains "slice.conv") == some true
#guard onlyType "int f(int x) { unsigned __int128 y = x; return x; }"
#guard onlyType "__int128 f(__int128 x) { return x; }"
-- Arithmetic at width 128 through a conversion back to `int`.
#guard (ids? "int f(int x) { return (int)((__int128)x + 1); }").map (·.contains "slice.conv") == some true

-- The slice's initialised objects are fully defined: no padding, no
-- unnamed bit-fields, no unions.
private def initialised : String :=
  "int a = 1; int t[4] = {1, 2}; int *p = &t[1]; int **q = &p; int *z = 0; int u[5] = {0};"
#guard ids? initialised == some []
#guard (masks? initialised).map (·.length) == some 6
#guard (masks? initialised).map (·.all allDefined) == some true
-- The mask does distinguish padding where there is some (outside the slice).
#guard (masks? "struct s { char c; int i; } v = {1, 2};").map (·.all allDefined) == some false

-- A GNU range initialiser of more than one element with a side effect,
-- or that reads an object (since lean-c-frontend's decision 56,
-- lean-c-frontend#318), goes
-- through a `__range.N` temporary of the enclosing block (an `int` local, assigned by the first
-- store and read by the others). The semantics evaluates no value early
-- while the assignment is pending (`RangeTemp`), so no read precedes it;
-- the temporary is still outside the slice (Codex review of PR 15, round 1).
private def range : String := "int g(void); int f(void) { int a[4] = {[0 ... 3] = g()}; return a[0]; }"
-- Refused for the temporary, and for the replicated read of it
-- (`checkReplicated`).
#guard ids? range == some ["slice.range", "slice.range"]
-- A user's shadowed `__range`, renamed `__range.N` but no temporary, read
-- by a range value: the value reads an object, so the frontend holds it
-- in a temporary of its own, refused for the temporary and for its
-- replicated read.
#guard ids? "int f(void) { int __range = 0; { int __range = 0; int a[3] = {[0 ... 1] = __range, [2] = ++__range}; return a[0]; } }" ==
  some ["slice.range", "slice.range"]
#guard (elab? range).map (fun p => p.functions.any fun f =>
  f.body.any fun b => b.locals.any isRangeTemp) == some true
-- A range without side effects is a store per element, with no temporary.
#guard ids? "int f(void) { int a[4] = {[0 ... 3] = 7}; return a[0]; }" == some []
-- A user's shadowed `__range` is renamed `__range.N` too, but keeps its
-- source name: not a range temporary.
#guard ids? "int f(void) { int __range = 1; { int __range = 2; return __range; } }" == some []
-- A range whose value has no side effect but reads an object: the
-- frontend evaluates it once into a temporary (decision 56), which the
-- first store assigns and the later ones read: outside the slice, for
-- the temporary (`checkLocal`) and for its replicated read
-- (`checkReplicated`), with or without another side effect, in an array
-- or in a member of its elements.
#guard ids? "int f(void) { int i = 0; int a[3] = {[0 ... 1] = i, [2] = ++i}; return 1 / (a[0] == a[1]); }" ==
  some ["slice.range", "slice.range"]
#guard ids? "struct P { int x, y; }; int f(void) { int i = 0; struct P p[2] = {[0 ... 1].x = i, [1].y = ++i}; return p[0].x; }" ==
  some ["slice.range", "slice.range"]
#guard ids? "int f(int n) { int a[2] = {[0 ... 1] = n + 1}; return a[0]; }" == some ["slice.range", "slice.range"]
-- The side effect between the two reads in layout order, and a range
-- whose elements are written out of order.
#guard ids? "struct P { int x, y; }; int f(void) { int i = 0; struct P p[2] = {[0 ... 1].x = i, [0].y = ++i}; return p[0].x; }" ==
  some ["slice.range", "slice.range", "slice.init-order"]
#guard ids? "int f(int n) { int a[3] = {[2] = n + 1, [0 ... 1] = n}; return a[0]; }" ==
  some ["slice.range", "slice.range", "slice.init-order"]
#guard ids? "struct P { int x, y; }; int f(int n) { struct P p[2] = {[0 ... 1] = {n, 1}}; return p[0].x; }" ==
  some ["slice.range", "slice.range", "slice.init-order"]
-- A value that reads nothing (a constant expression, an address) is in,
-- as are the same object read by distinct initialisers.
#guard ids? "int f(void) { int a[3] = {[0 ... 1] = 2 * 3 + (int)sizeof(long), [2] = 1}; return a[0]; }" == some []
#guard ids? "int f(void) { int x = 0; int *a[2] = {[0 ... 1] = &x}; return a[0] == a[1]; }" == some []
#guard ids? "int f(void) { int i = 0; int a[3] = {i, i, ++i}; return a[0]; }" == some []
-- A range with one element left after the overrides, whose value reads
-- an object: held in a temporary all the same (decision 56), so refused
-- for it (`checkLocal`); accepted before, while the frontend stored the
-- value in place (docs/COMPLETENESS.md, *GNU range designators*).
#guard ids? "int f(int n) { int a[2] = {[0 ... 1] = n, [1] = 0}; return a[0]; }" == some ["slice.range"]
-- The same with no store of the range left: refused for the temporary
-- alone. A range of one element gets no temporary: one store, accepted.
#guard ids? "int f(int n) { int a[2] = {[0 ... 1] = n, [0] = 1, [1] = 2}; return a[0]; }" == some ["slice.range"]
#guard ids? "int f(int n) { int a[1] = {[0 ... 0] = n}; return a[0]; }" == some []
#guard ids? "int f(int n) { int a[1] = {[0 ... 0] = n++}; return a[0] + n; }" == some []
-- Its value, the postfix increment's, and its side effect are checked end
-- to end against gcc by tests/intake/accept/range-one-postinc.c.
-- Under `sizeof`, whose operand the frontend does not evaluate (C17
-- 6.5.3.4p2) and erases: the range's temporary is left, and refused
-- (docs/COMPLETENESS.md); a plain list leaves nothing.
#guard ids? "int f(int n) { return sizeof((int[2]){[0 ... 1] = n}); }" == some ["slice.range"]
#guard ids? "int f(int n) { return sizeof((int[2]){n, n}); }" == some []
-- The frontend's test for a temporary is syntactic: an lvalue conversion
-- in an unevaluated arm counts (C17 6.5.15p4), so one surviving store
-- that reads nothing still has its temporary, refused; a fixed-size
-- `sizeof` operand, which the frontend does not keep, does not.
#guard ids? "int f(int n) { int a[2] = {[0 ... 1] = 1 ? 7 : n, [1] = 2}; return a[0]; }" == some ["slice.range"]
#guard ids? "int f(int n) { int a[2] = {[0 ... 1] = sizeof(n + 1)}; return a[0]; }" == some []
-- Nor an unselected `_Generic` association (C17 6.5.1.1p3); a selected
-- one that reads `n` does.
#guard ids? "int f(int n) { int a[2] = {[0 ... 1] = _Generic(0, int: 7, default: n)}; return a[0]; }" == some []
#guard ids? "int f(int n) { int a[2] = {[0 ... 1] = _Generic(0, int: n, default: 7)}; return a[0]; }" ==
  some ["slice.range", "slice.range"]
-- A braced range into an array member, with an address in the object:
-- accepted, where GCC 11.5 refuses it (docs/C-SEMANTICS.md, a program
-- outside GCC's dialect; lvcc main refused it for naming `r`).
#guard ids? "struct R { int x; int *p[1]; }; int f(void) { struct R r[2] = { [0 ... 1].p = { &r[0].x + 0 } }; return r[1].p[0] == &r[0].x; }" == some []
-- Two ranges with temporaries: one `checkLocal` report per temporary and
-- one `checkReplicated` report per initialiser.
#guard ids? "int f(int n, int m) { int a[4] = {[0 ... 1] = n, [2 ... 3] = m}; return a[0]; }" ==
  some ["slice.range", "slice.range", "slice.range"]
-- A block-scope static range whose constant value names an object it
-- does not evaluate: the pinned frontend folds it with no temporary
-- (lean-c-frontend#439), as GCC accepts it, and the intake admits it, with
-- both elements overridden too; the list, the one-element range and the
-- file-scope range pass `Slice.check` (the source driver refuses them
-- first, `driver.bool-init`; docs/COMPLETENESS.md, *GNU range designators*).
#guard
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c"
    "int f(int n) { static int a[2] = {[0 ... 1] = 0 && n}; return a[0]; }"
  !ds.any (·.severity == .error) && !(Elab.elaborate {} sys tu).2.any (·.severity == .error)
#guard ids? "int f(int n) { static int a[2] = {[0 ... 1] = 0 && n}; return a[0]; }" == some []
#guard ids? "int f(int n) { static int a[2] = {[0 ... 1] = 0 && n, [0] = 1, [1] = 2}; return a[0]; }" == some []
#guard ids? "int f(int n) { static int a[2] = {0 && n, 0 && n}; return a[0]; }" == some []
#guard ids? "int f(int n) { static int a[1] = {[0 ... 0] = 0 && n}; return a[0]; }" == some []
#guard ids? "int n; int a[2] = {[0 ... 1] = 0 && n}; int f(void) { return a[0]; }" == some []
-- A byte swap or bit count reads what its operand reads.
#guard ids? "int f(void) { unsigned i = 0; unsigned a[3] = {[0 ... 1] = __builtin_bswap32(i), [2] = ++i}; return a[0] == a[1]; }" ==
  some ["slice.range", "slice.range"]
-- A byte swap or bit count of a constant reads nothing either.
#guard ids? "int f(void) { unsigned a[2] = {[0 ... 1] = __builtin_bswap32(0x01020304U)}; return a[0] == a[1]; }" == some []
#guard ids? "int f(void) { int a[2] = {[0 ... 1] = __builtin_popcount(7U) + __builtin_clz(1U)}; return a[0]; }" == some []
-- Distinct initialisers that `#line` gives the same file, line and column
-- differ in their offsets.
#guard ids? "int f(int n) { int a[2] = {\n# 5 \"t.c\"\nn,\n# 5 \"t.c\"\nn}; return a[0]; }" == some []
-- A displaced designator before many reads: one sort, no rescans (out
-- of layout order, so refused by `checkInitOrder`).
#guard ids? ("int f(int x) { int a[200] = {" ++ String.intercalate ", "
  ((List.range 199).map fun k => s!"[{k + 1}] = x") ++ ", [0] = x}; return a[0]; }") == some ["slice.init-order"]

-- Designators that put the list out of layout order, when a value has a
-- side effect or reads an object (`checkInitOrder`): the frontend gives
-- the steps in list order (C17 6.7.9p19; lean-c-frontend#166), GCC 11
-- here in layout order (decision 43): the comma's write of `a[0]`
-- comes before the initialisation of `a[0]` in list order (so `a[0] ==
-- 1`), after it in layout order (GCC's 9).
#guard ids? "int f(void) { int a[2] = {[1] = (a[0] = 9, 2), [0] = 1}; return a[0]; }" == some ["slice.init-order"]
-- A value that names the object it initialises, which the frontend
-- evaluates in place, at its own step (lean-c-frontend's decision 56,
-- lean-c-frontend#318). Beside a zero step, one that may read or modify
-- an object is refused (`checkInitOrder`; `{a != 0}`, reading nothing, is
-- accepted; the witness below, a write to an unstored element, is refused
-- by `selfReadAt?` first, and `init_order_steps_rejected` isolates the
-- zero-step rule): the implicit zero's place among the stores is the
-- frontend's choice (6.7.9p19 leaves it open), which the intake does not
-- rely on, though here it gives GCC's results (a write, 9, and a read
-- after the implicit zero, 0). With no zero or string step a read of the
-- object is refused too (`selfReadAt?`): the semantics evaluates the
-- values in any order (`Step.initEarly`, C17 6.7.9p23; a value with the
-- implicit conversion as if by assignment only as the head step), so `{1, a[0]}`
-- may read `a[0]` before the store of 1, an indeterminate value
-- (docs/C-SEMANTICS.md, c17-147), though GCC reads it after (1).
#guard ids? "int f(void) { int a[3] = {[0] = 1, [2] = (a[1] = 9, 2)}; return a[1]; }" == some ["slice.init-order"]
#guard ids? "int f(void) { int a[2] = {1, a[0]}; return a[1]; }" == some ["slice.init-order"]
-- A subscript spelled as a dereference, and a computed or converted
-- index, are not constant paths (`selfPath?`): refused, for reads and
-- writes.
#guard ids? "int f(void) { int a[2] = {1, *(a + 0)}; return a[1]; }" == some ["slice.init-order"]
#guard ids? "int f(void) { int a[2] = {1, (*(a + 0) = 9, 2)}; return a[1]; }" == some ["slice.init-order"]
#guard ids? "int f(void) { int a[2] = {1, a[1 - 1]}; return a[1]; }" == some ["slice.init-order"]
#guard ids? "int f(void) { int a[2] = {1, (a[1 - 1] = 9, 2)}; return a[1]; }" == some ["slice.init-order"]
#guard ids? "int f(void) { int a[2] = {1, a[(int)0]}; return a[1]; }" == some ["slice.init-order"]
#guard ids? "int f(void) { int a[2] = {1, (a[(int)0] = 9, 2)}; return a[1]; }" == some ["slice.init-order"]
-- A range whose stores the overrides all drop, of a structure value: its
-- temporary alone is refused, with no advice to initialise it.
#guard ids? "struct P { int x; }; int f(void) { struct P s = {1}; struct P a[2] = {[0 ... 1] = s, [0] = {3}, [1] = {4}}; return a[0].x; }" ==
  some ["slice.range"]
-- A variable index may be an unstored element: refused.
#guard ids? "int f(int i) { int a[2] = {1, a[i]}; return a[1]; }" == some ["slice.init-order"]
-- An address test of the object inside a value that reads another
-- object: refused, conservatively (docs/COMPLETENESS.md).
#guard ids? "int f(int n) { int a[2] = {1, n + (a != 0)}; return a[1]; }" == some ["slice.init-order"]
-- An automatic array initialised from an array compound literal: the
-- pinned frontend refuses it (`init.array`, lean-c-frontend#444), as GCC
-- 11.5 does, whatever its elements (lvcc #829); a constant one for a
-- block-scope static array GCC accepts.
#guard ids? "int f(void) { int a[2] = (int[2]){1, 2}; return a[1]; }" == none
#guard ids? "int f(void) { int a[2] = (int[2]){1, a[0]}; return a[1]; }" == none
#guard ids? "int f(void) { static int a[2] = (int[2]){1, 2}; return a[1]; }" == some []
#guard ids? "int f(void) { int a[2] = {[1] = a[0]}; return a[1]; }" == some ["slice.init-order"]
/-- Refused: in an array of scalars (`selfReadAt?`), a read of an
element, stored by an earlier step or not (an unconverted value's read
may be evaluated before any store, an indeterminate value; the check is
syntactic, so a converted value's read is refused too), a write to an
element no earlier step stored and no later step stores a nonzero
constant into, a read and a write in one value, and any
use that may read or modify an object after an address or a write (one
that reads nothing, `a != 0`, is accepted: `self_write_stored_accepted`); in an object with a structure in it
(`compSelfUseAt?`, first), every value naming it that may read or modify
an object, the structure, union and call witnesses here. -/
theorem self_read_rejected : True := by
  run_tac do
    let r := ["struct S { unsigned char a, b; }; int f(void) { struct S s = {1, 1 / *(&s.b)}; return s.b; }",
      "struct S { unsigned char a, b; }; int f(void) { struct S s = {1, 1 / s.b}; return s.b; }",
      "int f(void) { int a[2] = {a[1], 1}; return a[0]; }",
      "int f(void) { int a[2] = {1, a[1]}; return a[0]; }",
      -- A read of an element an earlier step stores, which the value may
      -- be evaluated before (`Step.initEarly`), in each spelling.
      "int f(void) { int a[2] = {1, a[0]}; return a[1]; }",
      -- A character read too, whose early evaluation picks a byte
      -- (`Mem.LoadChar.pick`): the refusal is for any element type.
      "int f(void) { unsigned char a[2] = {1, a[0]}; return a[1]; }",
      "int f(void) { int a[2] = {1, a[0] + 1}; return a[1]; }",
      "int f(void) { int a[2] = {1, 0[a]}; return a[1]; }",
      -- The test is syntactic: a read in an arm or operand that is not
      -- evaluated is refused too (C17 6.5.15p4, 6.5.13p4), as is one
      -- that may be.
      "int f(void) { int a[2] = {1, 1 ? 2 : a[0]}; return a[1]; }",
      "int f(void) { int a[2] = {1, 0 && a[0]}; return a[1]; }",
      "int f(int n) { int a[2] = {1, n ? 7 : a[0]}; return a[1]; }",
      -- A read on the right of an assignment to another local.
      "int f(void) { int t; int a[2] = {1, t = a[0]}; return a[1] + t; }",
      "int g(unsigned char *); struct S { unsigned char a, b; }; int f(void) { struct S s = {1, g(&s.b)}; return s.b; }",
      "int f(void) { unsigned char *q; struct S { unsigned char *p; unsigned char b; } s = { &s.b, (q = s.p, 1 / *q) }; return s.b; }",
      "int g(void); unsigned char *q; int f(void) { struct S { unsigned char *p; unsigned char b; } s = { &s.b, (q = s.p, g()) }; return s.b; }",
      "struct S { union U { unsigned i; unsigned char c; } u; unsigned char t; unsigned v; }; int f(void) { struct S s = {{.i = 0u}, s.u.c = 0, 1u / (s.u.i >> 8)}; return s.v; }",
      "struct S { int a, b; }; int f(void) { struct S s = { &s.a != 0, s.a }; return s.b; }",
      -- Passing a stored element's address, in an array (`selfReadAt?`
      -- alone), and a stored element by value (a call is not looked into).
      "int put(int *); int f(void) { int a[2] = {1, put(&a[0])}; return a[1]; }",
      "int id(int); int f(void) { int a[2] = {1, id(a[0])}; return a[1]; }",
      -- A write and a read of a stored subobject in one value.
      "int f(void) { int a[2] = {1, (a[0] = 9, a[0])}; return a[1]; }",
      -- A write to the current destination, which no earlier step stored
      -- and no later step stores (C17 6.5.17p2 sequences it before the 2).
      "int f(void) { int a[2] = {1, (a[1] = 9, 2)}; return a[1]; }",
      -- A write to a subobject a later step stores 0 into: the pinned GCC
      -- (`-O0`) zeroes the array first and skips the stores of 0, so it
      -- returns 9, list order 0; in the first value too.
      "int f(void) { int a[12] = {1, (a[2] = 9, 2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}; return a[2]; }",
      "int f(void) { int a[12] = {(a[2] = 9, 1), 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}; return a[2]; }",
      -- A negative constant written with a unary minus (not an `.intConst`).
      "int f(void) { int a[3] = {1, (a[2] = 9, 2), -1}; return a[2]; }",
      -- A constant with a conversion, even one that keeps its value 3.
      "int f(void) { int a[3] = {1, (a[2] = 9, 2), 3U}; return a[2]; }",
      -- A constant that converts to 0 (`nonzeroStored` takes no conversion).
      "int f(void) { int a[12] = {1, (a[2] = 9, 2), 4294967296LL, 0, 0, 0, 0, 0, 0, 0, 0, 0}; return a[2]; }",
      -- An address stored, then a read of a stored element.
      "int f(void) { void *a[2] = {a, a[0]}; return a[1] != 0; }",
      -- An address stored, then a write of a stored element: refused
      -- after the address (`dirty`), conservatively.
      "int f(void) { void *a[2] = {a, (a[0] = 0, (void *)0)}; return a[1] != 0; }",
      "int f(void) { int a[12] = {1, (a[2] = 9, 2), [2 ... 11] = 0}; return a[2]; }",
      -- After a write, a second value writing only is refused too.
      "int f(void) { int a[3] = {1, (a[0] = 9, 2), (a[1] = 5, 3)}; return a[1]; }",
      -- After a write, a later read of a stored subobject.
      "int f(void) { int a[3] = {1, (a[0] = 9, 2), a[0]}; return a[2]; }",
      -- A compound literal of the structure's type, which the frontend
      -- elaborates as the braced list (GNU): C17 gives `s.a` the
      -- literal's 1; the steps give 9 with the second value evaluated in
      -- place, and 1 with it evaluated early (`Step.initEarly`); refused
      -- for any structure, the braced list included.
      "struct S { int a, b; }; int f(void) { struct S s = (struct S){1, (s.a = 9, 2)}; return 1 / (s.a == 1); }",
      "struct S { int a, b; }; int f(void) { struct S s[1] = {(struct S){1, (s[0].a = 9, 2)}}; return 1 / (s[0].a == 1); }",
      "struct S { int a, b; }; int f(void) { struct S s = {1, (s.a = 9, 2)}; return s.a; }",
      "struct S { int a, b; }; int f(void) { struct S s = {1, s.a ? 2 : 3}; return s.b; }"].map ids?
    unless r.all (· == some ["slice.init-order"]) do throwError m!"got {repr r}"
  trivial

/-- The self-use refusals give their own reasons: after a stored value
naming the object (a comparison of its address too), and for an
increment or compound assignment of a stored element. -/
theorem self_use_reasons : True := by
  run_tac do
    let msgs (src : String) : Option (List String) :=
      (elab? src).map fun p => (check p).toList.map (·.message)
    let has (src frag : String) : Bool :=
      (msgs src).map (fun ms => ms.length == 1 && ms.all (fun m => (m.splitOn frag).length > 1)) == some true
    -- A fixed-size `sizeof` of the object: erased by the frontend, no use.
    unless ids? "int f(void) { int a[2] = {sizeof a != 0, (a[0] = 9, 2)}; return a[1]; }" == some [] do
      throwError "sizeof of the object"
    unless has "int f(void) { int a[2] = {a != 0, (a[0] = 9, 2)}; return a[1]; }" "while reading nothing" do
      throwError "comparison before a write"
    unless has "int f(void) { int a[2] = {a != 0, a[0]}; return a[1]; }" "while reading nothing" do
      throwError m!"comparison: {repr (msgs "int f(void) { int a[2] = {a != 0, a[0]}; return a[1]; }")}"
    unless has "int f(void) { void *a[2] = {a, a[0]}; return a[1] != 0; }" "while reading nothing" do
      throwError "stored address"
    unless has "int f(void) { int a[2] = {1, ++a[0]}; return a[1]; }" "an increment, a compound assignment" do
      throwError "increment"
    unless has "int f(void) { int a[2] = {1, a[0] += 2}; return a[1]; }" "an increment, a compound assignment" do
      throwError "compound assignment"
    -- A write in the first value, to a member a later step stores the
    -- nonzero 2 into: refused by the member-step check (`compSelfUseAt?`),
    -- before the array rule could accept it.
    unless has "int f(void) { struct S { int x, y; } s = {(s.y = 9, 1), 2}; return s.y; }" "structure or union in it names the object" do
      throwError m!"first-value member write: {repr (msgs "int f(void) { struct S { int x, y; } s = {(s.y = 9, 1), 2}; return s.y; }")}"
    -- A stored element passed by value: a form not looked into (the
    -- argument's read may also come before the store, `Step.initEarly`).
    unless has "int id(int); int f(void) { int a[2] = {1, id(a[0])}; return a[1]; }" "a form the slice does not look into" do
      throwError "by-value call"
    -- An admitted simple assignment inside a form not looked into, or
    -- beside a use that is not a read: the write is not blamed.
    for src in ["int id(int); int f(void) { int a[2] = {1, id(a[0] = 9)}; return a[1]; }",
        "int f(void) { int a[2] = {1, (a[0] = 9, a != 0)}; return a[1]; }"] do
      unless has src "a form the slice does not look into" && !has src "an initialiser has a write" do
        throwError m!"admitted write blamed: {repr (msgs src)}"
    unless has "int f(void) { int a[2] = {1, (a[0] = 9, a != 0)}; return a[1]; }" "its address passed on or compared" do
      throwError "compared address"
    -- A read of a stored element: refused for an early read, which the
    -- semantics allows here; the same reason, conservatively, for a read
    -- the comma sequences after a write (C17 6.5.17p2) and for one under
    -- an implicit conversion as if by assignment, which is evaluated only
    -- as the head step (`convAtWrite`), after the store of 1.
    for src in ["int f(void) { int a[2] = {1, a[0]}; return a[1]; }",
        "int f(void) { int a[2] = {1, (a[0] = 9, a[0])}; return a[1]; }",
        "int f(void) { int a[2] = {1, (long)a[0]}; return a[1]; }"] do
      unless has src "it reads the object, found syntactically and refused conservatively" do
        throwError m!"self-read reason: {repr (msgs src)}"
    -- The boundary the converted case stands for: its second value is
    -- under a conversion as if by assignment (`convAtWrite`), so it is
    -- evaluated only as the head step; the unconverted one's is not.
    let flags (src : String) : Option (List Bool) := (elab? src).map fun p =>
      p.functions.toList.flatMap fun f => match f.body with
        | some { body := .block _ ss, .. } => ss.toList.flatMap fun
            | .init "a" st => st.toList.filterMap fun
                | .store _ v => some (VerifiedCC.C.convAtWrite v)
                | _ => none
            | _ => []
        | _ => []
    unless flags "int f(void) { int a[2] = {1, a[0]}; return a[1]; }" == some [false, false] &&
        flags "int f(void) { int a[2] = {1, (long)a[0]}; return a[1]; }" == some [false, true] do
      throwError m!"convAtWrite: {repr (flags "int f(void) { int a[2] = {1, (long)a[0]}; return a[1]; }")}"
    -- No diagnostic names a compiler-internal temporary.
    let rs := (elab? "struct P { int x; }; int f(int n) { struct P s = {1}; struct P a[2] = {[0 ... 1] = s, [0] = {3}, [1] = {4}}; int b[2] = {[0 ... 1] = n}; return a[0].x + b[0]; }").map
      fun p => (check p).toList.map (·.message)
    unless rs.map (fun ms => !ms.isEmpty && ms.all (fun m => (m.splitOn "__range").length == 1)) == some true do
      throwError m!"internal name: {repr rs}"
    -- A temporary of a type outside the slice is described, not named
    -- (`long double`: `double` is in the slice since #692's S3b).
    let rt := msgs "int f(long double n) { long double a[2] = {[0 ... 1] = n}; return 0; }"
    unless rt.map (fun ms => ms.any (fun m => m.startsWith "the temporary the frontend holds a GNU range designator's value in, in 'f', has type 'long double'") &&
        ms.all (fun m => (m.splitOn "__range").length == 1)) == some true do
      throwError m!"temporary type: {repr rt}"
    -- A destination computed from the object: another object modified.
    unless has "int f(void) { int out[2]; int a[2] = {1, (out[a[0]] = 2, 1)}; return a[1] + out[1]; }" "an object it designates through an index or pointer computed from it" do
      throwError "computed destination"
  trivial

/-- A compound literal or statement expression that does not mention the
object initialised is refused for itself (`slice.expr`) and gets no
self-use reason (`Expr.mentionsLocal`), also beside a permitted write; a
read of the object through a compound literal's element (an lvalue
conversion of a subscript of the literal, holding `a[1]`) gets one, and a
bare statement expression reading it is refused for itself alone
(`Expr.selfUsesStored` does not look into it). -/
theorem self_use_occurrence : True := by
  run_tac do
    let noOrder := ["struct S { int x, y; }; int f(void) { struct S s = {1, ((int[]){7})[0]}; return s.y; }",
      "struct S { int x, y; }; int f(void) { struct S s = {1, ({ int k = 2; k; })}; return s.y; }",
      "int f(void) { int a[2] = {1, ((int[]){7})[0]}; return a[1]; }",
      "int f(void) { int a[2] = {1, (((int[]){0})[0] = 2)}; return a[1]; }",
      "int f(void) { int a[3] = {1, (a[0] = 9, 2), ((int[]){7})[0]}; return a[2]; }",
      "int f(void) { int a[2] = {1, (a[0] = 9, ((int[]){7})[0])}; return a[1]; }",
      "int f(void) { int a[2] = {1, ({ a[1]; 2; })}; return a[1]; }"].map ids?
    unless noOrder.all (fun r => r.map (fun ids => ids.contains "slice.expr" && !ids.contains "slice.init-order") == some true) do
      throwError m!"unrelated literal: got {repr noOrder}"
    -- The destination of an assignment is looked at for the object too:
    -- a compound literal's element, assigned a write of a stored element.
    let d := ids? "int f(void) { int a[2] = {1, (((int[]){0})[0] = (a[0] = 9))}; return a[1]; }"
    unless d == some ["slice.expr"] do throwError m!"literal destination: got {repr d}"
    let c := ids? "int f(void) { int a[2] = {1, ((int[]){a[1]})[0]}; return a[1]; }"
    unless c.map (·.contains "slice.init-order") == some true do throwError m!"control: got {repr c}"
  trivial

/-- In an array of scalars, a write to a stored subobject or to one a
later step stores a nonzero constant into, and a scalar's whole-object
store, which has no prefill, are accepted. -/
theorem self_write_stored_accepted : True := by
  run_tac do
    let r := ["int f(void) { int a[2] = {(a[1] = 9, 1), 2}; return a[1]; }",
      -- A write from a later value to an element a later step stores a
      -- bare nonzero constant into.
      "int f(void) { int a[3] = {1, (a[2] = 9, 2), 3}; return a[2]; }",
      -- A negative enumeration constant: an `.intConst` other than 0.
      "enum { last = -1 }; int f(void) { int a[3] = {1, (a[2] = 9, 2), last}; return a[2]; }",
      -- After a write, a value naming the object that reads nothing.
      "int f(void) { int a[3] = {1, (a[0] = 9, 2), a != 0}; return a[2]; }",
      -- A write in a conditional's arm.
      "int f(int n) { int a[2] = {1, n ? 7 : (a[0] = 9)}; return a[1]; }",
      -- A write on the right of an assignment to another local.
      "int f(void) { int t; int a[2] = {1, t = (a[0] = 9)}; return a[1] + t; }",
      -- Two writes to stored elements in one value: the second is checked
      -- before `dirty` is set.
      "int f(void) { int a[3] = {1, 2, (a[0] = 3, a[1] = 4, 5)}; return a[2]; }",
      -- The reversed subscript is a constant path too.
      "int f(void) { int a[2] = {1, (0[a] = 9, 2)}; return a[1]; }",
      -- A write after the subobject's store, which GCC makes too (9).
      "int f(void) { int a[12] = {1, (a[0] = 9, 2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}; return a[0]; }",
      -- A write after an earlier explicit store of 0 (GCC zeroes the array,
      -- then stores the call's result into `a[0]`).
      "int g(void); int f(void) { int a[12] = {0, (a[0] = g(), 2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}; return a[0]; }",
      "int f(void) { int x = x + 1; return x; }"].map ids?
    unless r.all (· == some []) do throwError m!"got {repr r}"
  trivial
-- Another local's compound literal or statement expression: refused
-- for itself alone.
#guard ids? "int f(void) { int *x = (int[2]){1, 2}; int y = 0; return y; }" == some ["slice.expr"]
#guard ids? "int f(void) { int x = ({ int t = 1; t; }); int y = 0; return x + y; }" == some ["slice.expr"]
-- The first value is evaluated in place, before every store, in both orders.
#guard ids? "int f(void) { int a[2] = {(a[1] = 9, 1), 2}; return a[1]; }" == some []
-- A value that only takes an address in the object, out of layout
-- order: accepted, as it reads nothing (`Expr.initPure`), also within the
-- array or one past it (`&s.a[1]`, `s.a + 2`).
#guard ids? "struct S { int *x; int y; }; int f(void) { struct S s = {.y = 0, .x = &s.y}; return *s.x; }" == some []
#guard ids? "struct S { int a[2]; int *p; }; int f(void) { struct S s = {{1, 2}, &s.a[1]}; return *s.p; }" == some []
#guard ids? "struct S { int a[2]; int *p; }; int f(void) { struct S s = {{1, 2}, s.a + 2}; return s.p == s.a + 2; }" == some []
-- An address that may be undefined, beside a call that may end the
-- execution: it reads nothing, so accepted. If `first()` returns, the
-- addition is undefined in every order C17 6.7.9p23 allows (6.5.6p8); if
-- it ends the execution, the semantics, which evaluates the values in any
-- order (`Step.initEarly`), has both orders, as C17 does (GCC calls
-- `first()` first).
#guard ids? "int first(void); struct S { int x; int *p; }; int f(void) { struct S s = {first(), &s.x + 32}; return s.x; }" == some []
#guard ids? "int first(void); struct S { int a[2]; int *p; }; int f(void) { struct S s = {{first(), 0}, s.a + 3}; return s.a[0]; }" == some []
-- A GNU range replicating an address in the object: it reads nothing, so
-- no temporary, one store per element of the same value: accepted.
#guard ids? "struct S { int x; int *p[2]; }; int f(void) { struct S s = { .x = 3, .p = { [0 ... 1] = &s.x } }; return *s.p[1]; }" == some []
#guard ids? "struct P { int x, y; }; int g(void); int f(void) { struct P p = {.y = g(), .x = 1}; return p.x; }" ==
  some ["slice.init-order"]
#guard ids? "int f(int x, int y) { int a[2] = {[1] = x, [0] = y}; return a[0]; }" == some ["slice.init-order"]
-- Nested: a member of an element after a later element.
#guard ids? "struct P { int x, y; }; int f(int n) { struct P p[2] = {[1].x = n, [0].y = 2}; return p[0].y; }" ==
  some ["slice.init-order"]
-- Out of order but reading nothing, or in order with side effects: in.
#guard ids? "int f(void) { int a[3] = {[2] = 3, [0] = 1, [1] = 2 * 4}; return a[0]; }" == some []
-- A range whose replicated constant is written, in layout order, after
-- a later initialiser with a side effect (Codex round 3). Evaluated in
-- place, in list order, the side effect's write of `p[1].x` would come
-- after the range's store and survive, where GCC's order
-- overwrites it. The pinned frontend evaluates it in place (decision
-- 56), so list order keeps the 9: refused (`checkInitOrder`, first as a
-- value naming a structure, `compSelfUseAt?`; the stores are out of
-- layout order with a side effect besides).
#guard ids? "struct P { int x, y; }; int f(void) { struct P p[2] = {[0 ... 1].x = 1, [0].y = (p[1].x = 9, 2)}; return p[1].x; }" ==
  some ["slice.init-order"]
-- A range of a structure's members repeats their positions: refused, as
-- a precaution, when a value has a side effect.
#guard ids? "struct P { int x, y; }; int g(void); int f(void) { struct P p[3] = {[0 ... 1] = {7, 1}, [2].x = g()}; return p[0].x; }" ==
  some ["slice.init-order"]
#guard ids? "struct P { int x, y; }; int f(void) { int x = 0; struct P p = {.y = 1, .x = 2}; int *a[2] = {[1] = &x, [0] = 0}; return p.x + (a[0] == 0); }" == some []
#guard ids? "int g(void); int f(void) { int a[2] = {g(), [1] = g()}; return a[0]; }" == some []
-- A value with a side effect naming the object, with a zero or string
-- step, whose place in the list is unknown (Codex round 3): refused.
#guard ids? "struct A { int x; }; struct S { struct A a; int b; }; int f(void) { struct S s = {.b = (s.a.x = 9, 2), .a = {}}; return s.a.x; }" ==
  some ["slice.init-order"]
-- (The string step itself is in the slice; only the order is refused.)
#guard ids? "struct S { char s[4]; int b; }; int f(void) { struct S s = {.b = (s.s[0] = 'z', 1), .s = \"ab\"}; return s.s[0]; }" ==
  some ["slice.init-order"]
-- The object's address passed to a call, which may write through it.
#guard ids? "struct A { int x; }; struct S { struct A a; int b; }; int set(int *p); int f(void) { struct S s = {.b = set(&s.a.x), .a = {}}; return s.a.x; }" ==
  some ["slice.init-order"]
-- No value names the object: accepted.
#guard ids? "int g(void); int f(void) { int a[4] = {g()}; return a[0]; }" == some []
#guard ids? "struct S { int m, n; }; int f(int n) { struct S s = {.n = n}; return s.m; }" == some []

-- GNU `aligned(N)` on a function, on its definition or on another
-- declaration (the frontend keeps the largest in `FunctionDecl.align`).
#guard ids? "int f(void) __attribute__((aligned(64))); int f(void) { return 0; }" == some ["slice.align"]
#guard ids? "__attribute__((aligned(32))) int f(void) { return 0; }" == some ["slice.align"]
-- A used declaration only: no code of this unit is placed.
#guard ids? "int g(void) __attribute__((aligned(64))); int f(void) { return g(); }" == some []

/-! Unused definitions from system headers (`prune`, `intake`). A line
marker with flag 3 makes the following lines a system header, as the
external preprocessor writes them. -/

/-- Elaborate preprocessed text and run the intake, giving the rejection
identifiers and the symbols of the functions it keeps. -/
private def intake? (src : String) : Option (List String × List String) :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else
  let (q, rs) := intake sys.contains p
  some (rs.toList.map (·.id), q.functions.toList.map (·.symbol))

-- Brace elision through a nested structure: the frontend records an
-- unreferenced literal while probing the enclosing structure, which
-- `prune` removes (docs/design/SLICES.md), automatic and static: the
-- raw unit's literal is as the compiler emits it (`Slice.strOk`), so
-- neither is refused, and the pruned one has no literal left.
#guard (intake? "struct S { struct { char a[2]; } inner; int n; }; int f(void) { struct S s = { \"a\", 3 }; return s.inner.a[0] + s.n; }").map (·.1) == some []
#guard (ids? "struct S { struct { char a[2]; } inner; int n; }; int f(void) { struct S s = { \"a\", 3 }; return s.inner.a[0] + s.n; }").map (·.contains "slice.string") == some false
#guard (intake? "struct S { struct { char a[2]; } inner; }; struct S g = { \"a\" }; int f(void) { return g.inner.a[0]; }").map (·.1) == some []
#guard (ids? "struct S { struct { char a[2]; } inner; }; struct S g = { \"a\" }; int f(void) { return g.inner.a[0]; }").map (·.contains "slice.string") == some false

/-- A header with a helper outside the slice (a `long double` local, under
an integer signature, so a caller's rejection can come only from the
helper's body), one calling it, and a static object outside the slice. -/
private def sysHdr : String :=
  "# 1 \"/usr/include/h.h\" 1 3\n" ++
  "static inline int h_cls(int x) { long double y = x; return y != y; }\n" ++
  "static inline int h_wrap(int x) { return h_cls(x); }\n" ++
  "static long double h_obj;\n" ++
  "# 2 \"t.c\" 2\n"

-- Unused: removed, and the rest is in the slice.
#guard intake? (sysHdr ++ "int f(void) { return 0; }\n") == some ([], ["f"])

/-- The intake's rejection identifiers, and whether the frontend's
`checkWellTyped` still holds of the unit it keeps (`prune`). -/
private def intakeWT? (src : String) : Option (List String × Bool) :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else
  let (q, rs) := intake sys.contains p
  some (rs.toList.map (·.id), Check.checkWellTyped Target.x86_64_linux q matches .ok ())

/-- A system header's unused function whose block-scope static takes a
label's address, the static kept by a symbol attribute (`used`) or not. -/
private def labelHdr (attr : String) : String :=
  "# 1 \"/usr/include/h.h\" 1 3\n" ++
  s!"static inline void hf(void) \{ static void *t {attr} = &&L; L: ; }\n" ++
  "# 2 \"t.c\" 2\n" ++ "int f(void) { return 0; }\n"

/-- As `intakeWT?`, with whether the label address is refused and the C
names of the functions (both arrays) and objects the kept unit has. -/
private def intakeKept? (src : String) : Option (Bool × Bool × List String × List String) :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else
  let (q, rs) := intake sys.contains p
  some (rs.any (·.id == "slice.label-address"),
    Check.checkWellTyped Target.x86_64_linux q matches .ok (),
    (q.functions.toList ++ q.sharedFunctions.toList).map (·.name), q.globals.toList.map (·.name))

/-- `prune` keeps the function whose label a kept object's initialiser
takes (`labelOwner`), and only then: the kept unit still passes the
frontend's checker, and the intake refuses the label address. The object
is kept by a symbol attribute, or by a kept object that points to it (the
candidate edge); the owner may be a shared-name inline body
(`sharedFunctions`); and the folded bytes may hold no label address
(`static _Bool b = &&L;`). With no attribute both go, and nothing is
refused. -/
theorem prune_keeps_label_owner : True := by
  run_tac do
    let hdr (body : String) := "# 1 \"/usr/include/h.h\" 1 3\n" ++ body ++ "# 2 \"t.c\" 2\n" ++ "int f(void) { return 0; }\n"
    let used := intakeKept? (labelHdr "__attribute__((used))")
    let sect := intakeKept? (labelHdr "__attribute__((section(\"foo\")))")
    let none_ := intakeKept? (labelHdr "")
    let bool_ := intakeKept? (hdr "static inline int hb(void) { static _Bool b __attribute__((used)) = &&L; L: return b; }\n")
    let edge := intakeKept? (hdr ("static inline void hf(void) { static void *p = &&L; " ++
      "static void **q __attribute__((used)) = &p; L: ; }\n"))
    let shared := intakeKept? (hdr ("inline int hs(void) { static void *const p __attribute__((used)) = &&L; goto *p; L: return 1; }\n" ++
      "static int g(void) __asm__(\"hs\");\nstatic int g(void) { return 2; }\n"))
    let ok (r : Option (Bool × Bool × List String × List String)) (fn : String) (gs : List String) : Bool :=
      match r with
      | some (true, true, fs, gs') => fs.contains fn && gs.all gs'.contains
      | _ => false
    let kept := ok used "hf" ["t"] && ok sect "hf" ["t"] && ok bool_ "hb" ["b"] && ok edge "hf" ["p", "q"] && ok shared "hs" ["p"]
    unless kept && none_ == some (false, true, ["f"], []) do
      throwError m!"got {repr (used, sect, none_, bool_, edge, shared)}"
  trivial

/-- The names in the unit's `sharedFunctions` and `sharedGlobals`, before
the intake and in the unit it keeps (`prune`). -/
private def sharedNames? (src : String) : Option ((List String × List String) × (List String × List String)) :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else
  let (q, _) := intake sys.contains p
  let names (u : Program) := (u.sharedFunctions.toList.map (·.name), u.sharedGlobals.toList.map (·.name))
  some (names p, names q)

/-- A used header object and another `__asm__` name of its symbol: kept
together. -/
private def sharedObjUsedSrc : String :=
  "# 1 \"/usr/include/h.h\" 1 3\nstatic int x __asm__(\"s\") = 1; ext" ++ "ern int y __asm__(\"s\");\n" ++
  "# 2 \"t.c\" 2\nint f(void) { return x; }\n"

/-- An unused header object and another `__asm__` name of its symbol
(`sharedGlobals`): removed together. -/
private def sharedObjSrc : String :=
  "# 1 \"/usr/include/h.h\" 1 3\nstatic int x __asm__(\"s\") = 1; ext" ++ "ern int y __asm__(\"s\");\n" ++
  "# 2 \"t.c\" 2\nint f(void) { return 0; }\n"

/-- A kept function with an inline definition under another name of its
symbol (`sharedFunctions`) in a header, whose body has a string literal
(`sharedStrSrc`) or calls a header helper (`sharedCallSrc`): the literal
and the helper are kept with it. -/
private def sharedStrSrc : String :=
  "int puts(const char *);\nint k(void) __asm__(\"kk\");\nint k(void) { return 0; }\n" ++
  "# 1 \"/usr/include/h.h\" 1 3\ninline int k2(void) __asm__(\"kk\");\n" ++
  "inline int k2(void) { return puts(\"x\"); }\n# 2 \"t.c\" 2\nint f(void) { return k(); }\n"

private def sharedCallSrc : String :=
  "int k(void) __asm__(\"kk\");\nint k(void) { return 0; }\n" ++
  "# 1 \"/usr/include/h.h\" 1 3\nstatic int hh(void) { return 1; }\ninline int k2(void) __asm__(\"kk\");\n" ++
  "inline int k2(void) { return hh(); }\n# 2 \"t.c\" 2\nint f(void) { return k(); }\n"

/-- The kept inline body's other dependencies: a header function returning
`long double` that only it calls, and a header object of type `long
double` that only it reads, are kept and refused (`slice.type`, newly refused: main
discarded the body; #368). -/
private def sharedDblFnSrc : String :=
  "int k(void) __asm__(\"kk\");\nint k(void) { return 0; }\n" ++
  "# 1 \"/usr/include/h.h\" 1 3\nstatic long double hd(void) { return 1.0; }\ninline int k2(void) __asm__(\"kk\");\n" ++
  "inline int k2(void) { return hd() != 0; }\n# 2 \"t.c\" 2\nint f(void) { return k(); }\n"

private def sharedDblObjSrc : String :=
  "int k(void) __asm__(\"kk\");\nint k(void) { return 0; }\n" ++
  "# 1 \"/usr/include/h.h\" 1 3\nstatic long double xd = 1.0;\ninline int k2(void) __asm__(\"kk\");\n" ++
  "inline int k2(void) { return xd != 0; }\n# 2 \"t.c\" 2\nint f(void) { return k(); }\n"

/-- An unused header function and an inline definition under another
name of its symbol: both removed. -/
private def sharedUnusedFnSrc : String :=
  "# 1 \"/usr/include/h.h\" 1 3\nstatic int k(void) __asm__(\"kk\");\nstatic int k(void) { return 0; }\n" ++
  "inline int k2(void) __asm__(\"kk\");\ninline int k2(void) { return 1; }\n# 2 \"t.c\" 2\nint f(void) { return 0; }\n"

/-- `prune` keeps the other `__asm__` names of a symbol with their entry,
and removes them with it, so the unit it keeps stays well typed (the
frontend's `checkWellTyped`, which the driver runs on it). -/
theorem prune_shared_names : True := by
  run_tac do
    let r := [intakeWT? sharedObjSrc, intakeWT? sharedStrSrc, intakeWT? sharedCallSrc]
    unless r == [some ([], true), some ([], true), some ([], true)] do
      throwError m!"got {repr r}"
    -- The other names themselves: removed with an unused object, kept
    -- with a used one and with a kept function.
    let n := [sharedNames? sharedObjSrc, sharedNames? sharedObjUsedSrc, sharedNames? sharedCallSrc]
    unless n == [some (([], ["y"]), ([], [])), some (([], ["y"]), ([], ["y"])),
        some ((["k2"], []), (["k2"], []))] do
      throwError m!"got {repr n}"
    unless intakeWT? sharedObjUsedSrc == some ([], true) do throwError "the used object's unit"
    let d := [sharedDblFnSrc, sharedDblObjSrc].map fun src =>
      (intakeWT? src).map fun (ids, wt) => (ids.contains "slice.type", wt)
    unless d == [some (true, true), some (true, true)] && intakeWT? sharedUnusedFnSrc == some ([], true) do
      throwError m!"the body's dependencies: got {repr d}"
    unless sharedNames? sharedUnusedFnSrc == some ((["k2"], []), ([], [])) do
      throwError m!"the unused function's other name: got {repr (sharedNames? sharedUnusedFnSrc)}"
  trivial
-- Used, directly or through another helper: kept and checked.
-- The callers' own code is in the slice, so the `slice.type` refusals are
-- the helper's body's.
#guard (intake? (sysHdr ++ "int f(int d) { return h_cls(d); }\n")).map (fun r =>
  r.1.contains "slice.type" && r.2.contains "h_cls" && !r.2.contains "h_wrap") == some true
#guard (intake? (sysHdr ++ "int f(void) { return h_wrap(0); }\n")).map (fun r =>
  r.1.contains "slice.type" && r.2.contains "h_cls" && r.2.contains "h_wrap") == some true
-- The same helper in the user's file is checked even when unused.
#guard (intake? "static inline int h_cls(int x) { long double y = x; return y != y; }\nint f(void) { return 0; }\n").map
  (·.1.contains "slice.type") == some true
-- A header function with external linkage is not removed.
#guard (intake? ("# 1 \"/usr/include/h.h\" 1 3\nint e(long double x) { return 0; }\n# 2 \"t.c\" 2\n" ++
  "int f(void) { return 0; }\n")).map (fun r => r.2.contains "e" && !r.1.isEmpty) == some true

/-! Kernel-checked tests on hand-built programs, the regression tests of
the mutation checks (scripts/mutation_check.py) of the round-1 fixes of
PR 15's Codex review: the range temporary, function alignment and the
removal of unused header definitions. -/

private def at_ (f : String) : SrcPos := { file := f, line := 1, col := 1 }
private def intQ : QualType := .mk (.int .int) {} none
private def constIntQ : QualType := .mk (.int .int) { const := true } none
private def dblQ : QualType := .mk (.float .double) {} none
private def fltQ' : QualType := .mk (.float .float) {} none

/-- A function definition, in file `file`, returning `int` and taking
`params` (the body takes none of them). -/
private def mkFn (name file : String) (linkage : Linkage) (params : List QualType)
    (locals : Array LocalVar) (body : Stmt) (align : Option Nat := none) : FunctionDecl :=
  { name, symbol := name, type := .mk intQ params false true, linkage,
    definition := if linkage == .external then .external else .internal, isInline := false,
    noreturn := false, body := some { params := #[], locals, body }, align, loc := at_ file }

private def ret0 : Stmt := .block #[] #[.ret (some (.mk (.intConst 0) intQ .rvalue (at_ "t.c")))]

/-- `return g();` -/
private def retCall (g : String) : Stmt :=
  .block #[] #[.ret (some (.mk (.call (.mk (.conv .functionDecay
      (.mk (.var (.global g)) intQ .lvalue (at_ "t.c")) false false []) intQ .rvalue (at_ "t.c")) #[]
    (.mk intQ [] false true) false) intQ .rvalue (at_ "t.c")))]

private def unit (fs : Array FunctionDecl) : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], globals := #[], functions := fs,
    strings := #[] }

private def idsOf (rs : Array Rejection) : List String := rs.toList.map (·.id)

/-! The loops of milestone 4 (`do`, `for`, `break`, `continue`, C17
6.8.5, 6.8.6.2, 6.8.6.3) are in the slice, and every part of them is
checked: a `double` (outside the slice) in the condition, the step or the
body is rejected. -/

private def d0 : Expr := .mk (.intConst 0) dblQ .rvalue (at_ "t.c")
private def i0 : Expr := .mk (.intConst 0) intQ .rvalue (at_ "t.c")
/-- An operand of type `long double`, outside the slice with floats too. -/
private def ldQ : QualType := .mk (.float .longDouble) {} none
private def ld0 : Expr := .mk (.intConst 0) ldQ .rvalue (at_ "t.c")

/-- `int f(void) { ss; return 0; }` -/
private def inBody (ss : Array Stmt) : Program :=
  unit #[mkFn "f" "t.c" .external [] #[] (.block #[] (ss.push (.ret (some i0))))]

theorem loops_accepted :
    idsOf (check (inBody #[.for (some i0) (some i0) (.block #[] #[.break, .continue]) .none, .doWhile .continue i0,
      .for none none .break .none])) = [] := by
  decide +kernel

theorem doWhile_parts_checked :
    (idsOf (check (inBody #[.doWhile .null ld0])), idsOf (check (inBody #[.doWhile (.expr ld0) i0]))) =
      (["slice.type"], ["slice.type"]) := by
  decide +kernel

theorem for_parts_checked :
    (idsOf (check (inBody #[.for (some ld0) none .null .none])), idsOf (check (inBody #[.for none (some ld0) .null .none])),
      idsOf (check (inBody #[.for none none (.expr ld0) .none]))) = (["slice.type"], ["slice.type"], ["slice.type"]) := by
  decide +kernel

/-! The byte swaps and bit counts and `__builtin_unreachable` are in the
slice (milestone 4), and the operands are checked; the other builtins are
rejected (`slice.expr`). -/

private def uQ : QualType := .mk (.int .uint) {} none
private def voidQ : QualType := .mk .void {} none
private def boolQ : QualType := .mk (.int .bool) {} none
private def u0 : Expr := .mk (.intConst 0) uQ .rvalue (at_ "t.c")
private def bi (b : Builtin) (args : Array Expr) (q : QualType) : Expr := .mk (.builtin b args "" false) q .rvalue (at_ "t.c")

theorem bit_builtins_accepted :
    idsOf (check (inBody #[.expr (bi (.popcount 32) #[u0] intQ), .expr (bi (.bswap 32) #[u0] uQ),
      .expr (bi (.clz 64) #[u0] intQ), .expr (bi .unreachable #[] voidQ)])) = [] := by
  decide +kernel

/-- `__builtin_trap()` is in the slice since milestone 4 (`C.Step.trap`). -/
theorem trap_accepted : idsOf (check (inBody #[.expr (bi .trap #[] voidQ)])) = [] := by
  decide +kernel

theorem bit_builtin_operand_checked :
    idsOf (check (inBody #[.expr (bi (.popcount 32) #[ld0] intQ)])) = ["slice.type"] := by
  decide +kernel

/-- `__builtin_add_overflow`, `__builtin_sub_overflow` and
`__builtin_mul_overflow` are in the slice since milestone 4
(`C.Red.overflow`). -/
theorem overflow_builtins :
    (idsOf (check (inBody #[.expr (bi (.overflow .add) #[u0, u0, u0] boolQ),
        .expr (bi (.overflow .sub) #[u0, u0, u0] boolQ)])),
      idsOf (check (inBody #[.expr (bi (.overflow .mul) #[u0, u0, u0] boolQ)]))) = ([], []) := by
  decide +kernel

/-- The varargs builtins are refused; `__builtin_memcpy` is refused
unless its pointers are converted to `void *` and its size is a constant
`size_t` from 0 to 4096 (`Slice.memcpyLen?`): here all three operands
are `unsigned int` zeros. -/
theorem other_builtins_rejected :
    (idsOf (check (inBody #[.expr (bi .vaEnd #[u0] voidQ)])),
      idsOf (check (inBody #[.expr (bi .memcpy #[u0, u0, u0] (.mk (.pointer voidQ) {} none))]))) =
      (["slice.expr"], ["slice.expr", "slice.expr", "slice.expr"]) := by
  decide +kernel

private def sizeQ : QualType := .mk (.int .ulong) {} none
private def ulc (v : Int) : Expr := .mk (.intConst v) sizeQ .rvalue (at_ "t.c")
private def sizeofQ (v : Nat) : Expr := .mk (.sizeofType intQ v false) sizeQ .rvalue (at_ "t.c")
private def convUl (k : ConvKind) (v : Int) (cast : Bool := false) : Expr :=
  .mk (.conv k (.mk (.intConst v) intQ .rvalue (at_ "t.c")) cast false []) sizeQ .rvalue (at_ "t.c")

/-- The sizes of `__builtin_memcpy` the slice admits (`memcpyLen?`): a
constant or `sizeof` of type `size_t` from 0 to 4096 (`16UL`, `sizeof x`),
or an `int` constant converted to `size_t` as if by assignment (a
literal `16`) or by a cast; not a negative one, one above 4096, or one
under another conversion. -/
theorem memcpy_sizes :
    [memcpyLen? #[] (ulc 0), memcpyLen? #[] (ulc 4096), memcpyLen? #[] (ulc 4097), memcpyLen? #[] (ulc (-1)),
      memcpyLen? #[] (sizeofQ 8), memcpyLen? #[] (sizeofQ 4097),
      memcpyLen? #[] (convUl .assign 16), memcpyLen? #[] (convUl .cast 4096 true), memcpyLen? #[] (convUl .assign 4097),
      memcpyLen? #[] (convUl .intPromotion 16), memcpyLen? #[] u0] =
      [some 0, some 4096, none, none, some 8, none, some 16, some 4096, none, none, none] := by
  decide +kernel

private def vpQ : QualType := .mk (.pointer voidQ) {} none
private def mcIntPtrQ : QualType := .mk (.pointer intQ) {} none
/-- A null `int *` converted to `void *`: a `__builtin_memcpy` pointer. -/
private def vp0 : Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .nullToPointer i0 false false []) mcIntPtrQ .rvalue (at_ "t.c")) false false [])
    vpQ .rvalue (at_ "t.c")
private def mc : Expr := bi .memcpy #[vp0, vp0, ulc 0] vpQ
/-- `e` converted to `const void *`, as a source operand is. -/
private def cvp (e : Expr) : Expr :=
  .mk (.conv .pointerToPointer e false false []) (.mk (.pointer (.mk .void { const := true } none)) {} none) .rvalue (at_ "t.c")
private def toVoid (e : Expr) : Expr := .mk (.conv .toVoid e true false []) voidQ .rvalue (at_ "t.c")

/-- The value of `__builtin_memcpy` (a `void *`, outside the slice's
types) is admitted only where it is discarded (`checkExpr`'s
`discarded`): as an expression statement, the third clause of a `for`,
the operand of a cast to `void`, or the left operand of a comma. Used as
a condition or as another copy's source, it is refused. -/
theorem memcpy_value_discarded :
    [idsOf (check (inBody #[.expr mc, .expr (toVoid mc), .expr (.mk (.comma mc i0) intQ .rvalue (at_ "t.c")),
        .for (some i0) (some mc) .null .none])),
      idsOf (check (inBody #[.ite mc .null .null])),
      idsOf (check (inBody #[.expr (bi .memcpy #[vp0, cvp mc, ulc 0] vpQ)]))] =
      [[], ["slice.expr"], ["slice.expr"]] := by
  decide +kernel

/-- A `__builtin_memcpy` whose size is a `sizeof` or alignof marked
`erasedVM` is refused (the size path does not reach `checkExpr`); the
unmarked `sizeof` is admitted. -/
theorem memcpy_size_erased_vm_rejected :
    idsOf (check (inBody #[.expr (bi .memcpy #[vp0, vp0, .mk (.sizeofType intQ 4 true) sizeQ .rvalue (at_ "t.c")] vpQ)])) = ["slice.vla"] ∧
      idsOf (check (inBody #[.expr (bi .memcpy #[vp0, vp0, .mk (.alignofType intQ 4 true) sizeQ .rvalue (at_ "t.c")] vpQ)])) = ["slice.vla"] ∧
      idsOf (check (inBody #[.expr (bi .memcpy #[vp0, vp0, .mk (.alignofType intQ 4 false) sizeQ .rvalue (at_ "t.c")] vpQ)])) = ["slice.expr"] ∧
      idsOf (check (inBody #[.expr (bi .memcpy #[vp0, vp0, sizeofQ 4] vpQ)])) = [] := by
  decide +kernel

private def convOf (q : QualType) : Expr :=
  .mk (.conv .cast (.mk (.intConst 16) q .rvalue (at_ "t.c")) true false []) sizeQ .rvalue (at_ "t.c")

/-- A size of `__builtin_memcpy` that converts a constant has it of an
integer type of the slice, `const` or not (issue #28: the judgement also
admits an enumerated, `__int128` or `volatile` one, which `Typed` does
not and the frontend never gives a literal). -/
theorem memcpy_size_const_type :
    [memcpyLen? #[] (convOf intQ), memcpyLen? #[] (convOf (.mk (.enum 0) {} none)),
      memcpyLen? #[] (convOf (.mk (.int .int128) {} none)), memcpyLen? #[] (convOf (.mk (.int .int) { const := true } none)),
      memcpyLen? #[] (convOf (.mk (.int .int) { volatile := true } none))] =
      [some 16, none, none, some 16, none] := by
  decide +kernel

/-- `__builtin_memcpy` has type `void *` (issue #28: the judgement
admits a qualified or aligned pointer, `Typed` does not; and `const void *`,
which C17 7.24.2.1p1 does not). -/
theorem memcpy_type_unqualified :
    [idsOf (check (inBody #[.expr (bi .memcpy #[vp0, vp0, ulc 0] (.mk (.pointer voidQ) { const := true } none))])),
      idsOf (check (inBody #[.expr (bi .memcpy #[vp0, vp0, ulc 0]
        (.mk (.pointer (.mk .void { const := true } none)) {} none))])),
      idsOf (check (inBody #[.expr (bi .memcpy #[vp0, vp0, ulc 0] (.mk (.pointer voidQ) { align := 16 } none))]))] =
      [["slice.expr"], ["slice.expr"], ["slice.expr"]] := by
  decide +kernel

/-- The `slice.type` messages of `check` of a C23 unit (GNU), or `none`
if elaboration failed. -/
private def sig23? (src : String) : Option (List String) :=
  let d : Dialect := { std := .c23, gnu := true }
  let (tu, ds, sys) := Syntax.parseTextFull d "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate { dialect := d } sys tu
  if ds'.any (·.severity == .error) then none else
    some (((check p).toList.filter (·.id == "slice.type")).map (·.message))

/-- The rejection identifiers of `check` of a C23 unit (GNU), or `none`
if elaboration failed. -/
private def ids23? (src : String) : Option (List String) :=
  let d : Dialect := { std := .c23, gnu := true }
  let (tu, ds, sys) := Syntax.parseTextFull d "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate { dialect := d } sys tu
  if ds'.any (·.severity == .error) then none else some ((check p).toList.map (·.id))

-- A C23 enumeration with a fixed underlying type gives its constants
-- the enumerated type (C23, *Enumeration specifiers*), so a size `N` of it reaches the
-- restriction from source, whatever the underlying type; and so does an
-- enumeration without one with a constant outside the range of `int`,
-- whose constants all have the enumerated type after its closing brace
-- (C23; the frontend does it in GNU17 too, with a warning). Since
-- docs/design/ENUMS.md E3-i a size of a multi-byte enumerated type with a
-- fixed underlying type is in (`Slice.memcpyLen?` takes the table), and
-- since E3b one of a GNU enumeration outside `int` (compatible with
-- `unsigned long`). A C17 enumeration constant has type `int`
-- (C17 6.7.2.2p3), and is in. Both fixed-underlying fixtures, the
-- `unsigned long` one too, reach `memcpyLen?`'s converted arm: an
-- enumerated type is not `.int .ulong`, so the frontend converts the
-- argument to `size_t` (`convertAssign`). The direct arm, a constant of an
-- enumerated type compatible with `unsigned long`, is pinned by a
-- constructed operand (`ei_memcpy_enum_len_direct`).
#guard ids23? "enum count : unsigned int { N = 1 }; void f(int *d, int *s) { __builtin_memcpy(d, s, N); }" =
  some []
#guard ids23? "enum count : unsigned long { N = 1 }; void f(int *d, int *s) { __builtin_memcpy(d, s, N); }" =
  some []
#guard ids23? "enum count { N = 1, WIDE = 4294967296UL }; void f(int *d, int *s) { __builtin_memcpy(d, s, N); }" =
  some []
#guard ids? "enum count { N = 1, WIDE = 4294967296UL }; void f(int *d, int *s) { __builtin_memcpy(d, s, N); }" =
  some []
#guard ids? "enum count { N = 1 }; void f(int *d, int *s) { __builtin_memcpy(d, s, N); }" = some []
-- A member of an enumeration with the fixed underlying type `bool` is
-- one byte, so it has no slice kind (`Slice.enumSliceKind?`) and stays
-- out of structures and unions (`Slice.memberEnumOk`; docs/design/ENUMS.md
-- E3-i keeps `CType.boolHeld`'s exclusion for it), here beside an
-- `unsigned char`; one with the fixed underlying type `unsigned int` is in.
#guard (ids23? "enum B : bool { F, T }; union u { enum B b; unsigned char c; } g;").map (·.contains "slice.type") = some true
#guard ids23? "enum W : unsigned int { F, T }; union u { enum W w; unsigned v; } g;" = some []

/-! String literals (the strings slice) are in the slice as expressions: a
literal designates its array object, which the compiler emits as a
read-only global of the unit (`Compile.Lower.strGlobal`), so `check`
asks only that each literal be as it emits them (`slice.string`,
`Slice.stringsOk`: by `Slice.strOk`, a code unit, of a width of 1, 2 or
4 bytes, in range, its symbol no name of the unit nor an earlier
literal's; by `Slice.litOk`, named `.str.owner.N` with `N` decimal, fewer than
`2 ^ 32` code units). `prune` still
removes the literals no kept definition designates (the literal of
`sizeof "abc"`, an object of the elaborated unit, `Program.strings`). A
literal whose address a static initialiser takes is in the slice too:
its relocation names `.str.owner.N`, which `Names.check` leaves to
`Slice.stringsOk` (`Names.isLit`). -/

theorem string_unit_checked :
    (idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.0", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.0", elem := .char, units := #[] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.0", elem := .char, units := #[256] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.0", elem := .char, units := #[0] },
        { symbol := ".str.f.0", elem := .char, units := #[0] }] })) =
      ([], ["slice.string"], ["slice.string"], ["slice.string"]) := by
  decide +kernel

/-- The literals' names and element types: `.str.owner.N`, the owner an
identifier and `N` decimal (`Slice.litName`, `Slice.ownedTail`,
lean-c-frontend#405), and 1, 2 or 4 bytes wide with every code unit in
range. Not the frontend's other owned spellings: no owner (`.str.0`), a
later definition or declaration as the owner (`.str.f.def1.0`), the `sN`
of code checked but not evaluated, or a further `.K`. -/
theorem string_unit_names :
    (idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.17", elem := .ushort, units := #[65535, 0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.x", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := "s", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.0", elem := .long, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.0", elem := .ushort, units := #[65536] }] })) =
      ([], ["slice.string"], ["slice.string"], ["slice.string"], ["slice.string"], ["slice.string"]) := by
  decide +kernel

theorem string_unit_owned_names :
    [idsOf (check { inBody #[] with strings := #[{ symbol := ".str._g1.3", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.0", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.def1.0", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.s0", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.0.0", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.1f.0", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str..0", elem := .char, units := #[0] }] }),
      idsOf (check { inBody #[] with strings := #[{ symbol := ".str.f.decl0.0", elem := .char, units := #[0] }] })] =
      [[], ["slice.string"], ["slice.string"], ["slice.string"], ["slice.string"], ["slice.string"],
        ["slice.string"], ["slice.string"]] := by
  decide +kernel

/-- A literal's symbol is no name the unit declares (here a function
`.str.f.0`, as an `__asm__` label could name one). -/
theorem string_unit_decl :
    idsOf (check { unit #[mkFn ".str.f.0" "t.c" .external [] #[] (.block #[] #[.ret (some i0)])] with
      strings := #[{ symbol := ".str.f.0", elem := .char, units := #[0] }] }) = ["slice.string"] := by
  decide +kernel

-- On source, a declaration whose assembler name is a literal's makes the
-- frontend rename the literal (`.str.f.0.0`), which `litName` refuses.
#guard (ids? "int x __asm__(\".str.f.0\"); int f(void) { return \"hi\"[0]; }").map
  (·.contains "slice.string") == some true
-- The frontend's names: a literal in a function is owned by it, one in a
-- file-scope initialiser by its declarator.
#guard (elab? "const char *s = \"hi\"; int f(void) { return \"ab\"[0]; }").map
  (fun p => p.strings.toList.map (·.symbol)) == some [".str.s.0", ".str.f.0"]
-- A literal reads nothing (`ExprNode.readsNothing`): a designated or a
-- GNU range initialiser of literals is in the slice.
#guard ids? "int f(void) { struct S { char *p; int n; } s = {.n = 1, .p = \"hi\"}; return s.p[0] + s.n; }" == some []
#guard ids? "int f(void) { char *p[2] = {[0 ... 1] = \"hi\"}; return p[0][0] + p[1][0]; }" == some []

#guard ids? "int f(void) { return sizeof \"abc\"; }" == some []
#guard ids? "int f(void) { const char *p = \"hi\"; return p[0]; }" == some []
-- A literal's address in a static initialiser is in the slice: `Names`
-- leaves the unit's literals' symbols (`.str.owner.N`) to `Slice.stringsOk`.
#guard ids? "const char *s = \"hi\";" == some []
#guard ids? "static const char *w[] = {\"a\", \"bc\", 0}; const char *t = \"xyz\" + 1;" == some []
#guard (elab? "const char *s = \"hi\";").map (fun p => idsOf (VerifiedCC.Frontend.Names.check p)) == some []
#guard (elab? "static const char *w[] = {\"a\", \"bc\", 0}; const char *t = \"xyz\" + 1;").map
  (fun p => idsOf (VerifiedCC.Frontend.Names.check p)) == some []
-- Only the exact symbols of the unit's literals: in a unit with a
-- literal, an object named `.str.s.9` is still refused, with its reference.
#guard (elab? "int y __asm__(\".str.s.9\"); int *p = &y; const char *s = \"hi\";").map
  (fun p => idsOf (VerifiedCC.Frontend.Names.check p)) == some ["names.symbol", "names.symbol"]
-- Only the unit's literals are left out: an object named `.str.p.0` is
-- still refused, as a definition and as an initialiser's name.
#guard (elab? "int y __asm__(\".str.p.0\"); int *p = &y;").map (fun p => idsOf (VerifiedCC.Frontend.Names.check p)) ==
  some ["names.symbol", "names.symbol"]
-- A literal the frontend renames past such a name (`.str.s.0.0`) is
-- refused by the strings slice (`Slice.litName`), not admitted.
#guard ids? "int y(void) __asm__(\".str.s.0\"); const char *s = \"hi\";" == some ["slice.string"]
#guard (elab? "int y(void) __asm__(\".str.s.0\"); const char *s = \"hi\";").map
  (fun p => idsOf (VerifiedCC.Frontend.Names.check p)) == some []
#guard (intake? "int f(void) { return sizeof \"abc\"; }").map (·.1) == some []
#guard (intake? ("# 1 \"/usr/include/h.h\" 1 3\nstatic inline char h_s(void) { return \"ab\"[0]; }\n" ++
  "# 2 \"t.c\" 2\nint f(void) { return 0; }\n")) == some ([], ["f"])
#guard (intake? ("# 1 \"/usr/include/h.h\" 1 3\nstatic inline char h_s(void) { return \"ab\"[0]; }\n" ++
  "# 2 \"t.c\" 2\nint f(void) { return h_s(); }\n")).map (·.1.contains "slice.string") == some false

/-! Arrays initialised from string literals (the strings slice, C17
6.7.9p14, p15) are in: a string step of an automatic array
(`InitStep.string`, checked by `compInitStep` and `strArrOk`) and the
typed string initialiser of a static one (`StaticInit.string`, the code
units retained for the destination, see `LeanCFrontend.Elab.toStatic`;
the startup bytes are `GlobalInit.flat`). Such
an initialiser carries the code units and references no literal object;
an unreferenced `Program.strings` entry the elaboration may still record
(brace elision into a nested member) is removed by `prune`; for the
unit's verdict see `Slice.intake`. For an automatic array's `InitStep.string` see
`Slice.compInitStep` and `Slice.strArrOk` (the rule is
`C.Step.initString`); for a static array's `StaticInit.string` see
`Slice.checkStaticInit` and `Slice.checkGlobal`. -/

#guard ids? "int f(void) { char b[] = \"ok\"; return b[0]; }" == some []
#guard ids? "int f(void) { char b[8] = \"hi\"; unsigned char c[3] = \"abc\"; return b[7] + c[2]; }" == some []
#guard ids? "struct S { int n; char s[4]; }; int f(void) { struct S x = { 1, \"ab\" }; return x.s[1]; }" == some []
#guard ids? "int f(void) { int w[3] = L\"ab\"; unsigned short u[] = u\"a\"; return w[0] + u[0]; }" == some []
#guard ids? "char g[] = \"hey\"; static char h[9] = \"x\"; int f(void) { return g[1] + h[8]; }" == some []
-- const arrays from literals (the qualifiers slice), automatic and static.
#guard ids? "const char g[] = \"ok\"; int f(void) { const unsigned char s[4] = \"ab\"; return s[0] + g[1]; }" == some []
-- A member of a volatile object (C17 6.5.2.3p3, 6.7.3p9: the member's
-- `char` elements are volatile; `C.volAbove` detects the enclosing
-- qualification): refused, as an automatic object with a volatile part
-- and by the initialiser's step (`compInitStep`, c-2c), the same member
-- of a non-volatile object accepted.
#guard ids? "struct S { char s[3]; }; int f(void) { volatile struct S x = {\"ab\"}; return 0; }" ==
  some ["slice.volatile", "slice.volatile"]
#guard ids? "struct S { char s[3]; }; int f(void) { struct S x = {\"ab\"}; return x.s[0]; }" == some []
-- GCC's static initialiser of a flexible array member (a GNU extension,
-- `GlobalInit.flexCount`, lean-c-frontend#214): refused as an initialiser
-- (`slice.init`), beside the structure's type; with no elements given it
-- is not (tests/intake/reject/flexarray-static-init.c).
#guard (elab? "struct S { int n; int a[]; }; struct S s = {2, {3, 4}};").map (fun p =>
  (p.globals.toList.map (·.init.map (·.flexCount)), ((check p).toList.filter (·.id == "slice.init")).map (·.message)))
  == some ([some 2], ["the initialiser of the global 's' gives its flexible array member elements (a GNU extension), outside the slice"])
-- One element: both refusals, the initialiser's and the type's.
#guard (elab? "struct S { int n; int a[]; }; struct S s = {1, {3}};").map (fun p =>
  (p.globals.toList.map (·.init.map (·.flexCount)),
    let ids := (check p).toList.map (·.id); ids.contains "slice.init" && ids.contains "slice.type"))
  == some ([some 1], true)
-- Elements of no bytes (a GNU empty structure): the count, not the extent,
-- decides (`Slice.checkGlobal`), so the initialiser is refused although
-- the object's data is `sizeof` the structure, 4 bytes.
#guard (elab? "struct E {}; struct S { int n; struct E a[]; }; struct S s = {1, {{}}};").map (fun p =>
  (p.globals.toList.map (·.init.map fun i => (i.flexCount, i.flat.foldl (· + LeanCFrontend.Check.itemSize ·) 0)),
    ((check p).toList.filter (·.id == "slice.init")).map (·.message),
    ((check p).toList.map (·.id)).contains "slice.type"))
  == some ([some (1, 4)],
    ["the initialiser of the global 's' gives its flexible array member elements (a GNU extension), outside the slice"],
    true)
-- No elements, the member omitted or given an explicitly empty GNU
-- initialiser: the type's refusal alone.
#guard (elab? "struct S { int n; int a[]; }; struct S s = {2, {}};").map (fun p =>
  (p.globals.toList.map (·.init.map (·.flexCount)),
    let ids := (check p).toList.map (·.id); (ids.contains "slice.init", ids.contains "slice.type")))
  == some ([some 0], (false, true))
#guard (elab? "struct S { int n; int a[]; }; struct S s = {1};").map (fun p =>
  (p.globals.toList.map (·.init.map (·.flexCount)),
    let ids := (check p).toList.map (·.id); (ids.contains "slice.init", ids.contains "slice.type")))
  == some ([some 0], (false, true))
-- The wide case (C17 6.7.9p15): the same refusal.
#guard ids? "int f(void) { volatile unsigned short s[3] = u\"ab\"; return 0; }" ==
  some ["slice.volatile", "slice.volatile"]
-- The initialiser's refusal is reported at the declaration (its `loc`),
-- not at the statement before it.
#guard (elab? "int f(void) {\n  int n = 0;\n  n++;\n  volatile char s[3] = \"ab\";\n  return n;\n}").map
  (fun p => ((check p).toList.filter (·.id == "slice.volatile")).map (·.loc.map (·.line))) == some [some 4, some 4]
-- So is a zero step's (the implicit zero of the rows `m`, C17 6.7.9p21).
#guard (elab? "struct S { char m[2][4]; int n; };\nint f(void) {\n  int k = 0;\n  k++;\n  struct S s = { .n = 1 };\n  return k;\n}").map
  (fun p => let l := ((check p).toList.filter (·.id == "slice.init")).map (·.loc.map (·.line))
    !l.isEmpty && l.all (· == some 5)) == some true
-- A compatible enumeration element type (C17 6.7.9p15, 6.7.2.2p4): an
-- array of enumerations is in the slice (docs/design/ENUMS.md E3-i), but
-- its initialisation from a wide string is not (`slice.init`), at file
-- scope (`Slice.checkGlobal`) or automatic (`Slice.strArrOk`).
#guard ids? "enum E { A = 0 }; enum E a[] = U\"ab\";" == some ["slice.init"]
#guard ids? "enum E { A = 0 }; int f(void) { enum E a[] = U\"ab\"; return 0; }" == some ["slice.init"]
-- For its `slice.init` message see `Slice.strWhy` and `QualType.show`.
#guard (elab? "enum E { A = 0 }; int f(void) { enum E a[] = U\"ab\"; return 0; }").map (fun p =>
  ((check p).toList.filter (·.id == "slice.init")).map (fun m => m.message.startsWith "a string initialiser of a destination of type '" &&
    (m.message.splitOn "enum").length > 1 &&
    m.message.endsWith "(only arrays of a known length of a non-enumerated integer type)")) == some [true]
-- A static volatile array, or a volatile structure with a string member,
-- at file scope or `static`: flattened startup data, no string step, so
-- no `slice.init`; the array is in (c-2c), the structure is not a
-- volatile object of the slice (`slice.volatile`; the driver's
-- `bounds.volatile` is a separate check, `Compile.sourceCheck`).
#guard ids? "int f(void) { static volatile char a[3] = \"ab\"; return 0; }" == some []
#guard ids? "struct S { char s[3]; }; volatile struct S x = {\"ab\"};" == some ["slice.volatile"]
-- A pointer initialised from a literal designates the literal's object.
#guard ids? "int f(void) { char *p = \"ab\"; return p[0]; }" == some []

private def chQ : QualType := .mk (.int .char) {} none
private def arrOf (e : QualType) (n : Nat) (q : Quals := {}) : QualType := .mk (.array e (.fixed n)) q none
private def sVar (ty : QualType) : LocalVar := { name := "s", source := "s", type := ty, align := 1, loc := at_ "t.c" }
/-- `int f(void) { T s = ...; return 0; }`, the initialiser's steps `steps`. -/
private def withS (ty : QualType) (steps : Array InitStep) : Program :=
  unit #[mkFn "f" "t.c" .external [] #[sVar ty] (.block #["s"] #[.init "s" steps, .ret (some i0)])]

/-- The elaborated forms of `char s[] = "ok"` (its bound completed to 3),
`char s[8] = "hi"` (zero-filled) and `char s[3] = "abc"` (the null
dropped) are accepted; the source fixture checks the inferred bound. -/
theorem string_init_accepted :
    (idsOf (check (withS (arrOf chQ 3) #[.string #[] #[111, 107, 0] 3])),
      idsOf (check (withS (arrOf chQ 8) #[.string #[] #[104, 105, 0] 3])),
      idsOf (check (withS (arrOf chQ 3) #[.string #[] #[97, 98, 99, 0] 3]))) = ([], [], []) := by
  decide +kernel

/-- String steps with counts `Slice.strArrOk` refuses (see there and
`C.Step.initString`) are refused. -/
theorem string_init_counts :
    (idsOf (check (withS (arrOf chQ 3) #[.string #[] #[97, 0] 1])),
      idsOf (check (withS (arrOf chQ 2) #[.string #[] #[97, 98, 99, 0] 2])),
      idsOf (check (withS (arrOf chQ 3) #[.string #[] #[97, 0] 3])),
      idsOf (check (withS (arrOf chQ 2) #[.string #[] #[97, 98, 0] 3]))) =
      (["slice.init"], ["slice.init"], ["slice.init"], ["slice.init"]) := by
  decide +kernel

/-- `strArrOk` refuses an array with a volatile element type, and one
inside a volatile array (`C.volAbove`). The second is a synthetic AST
that isolates `volAbove`: the qualifier on the outer array node, the row
passed unqualified. The frontend elaborates C17's `volatile char
a[2][3]` with the qualifier on the elements (C17 6.7.3p9); the source
case is the volatile structure guard above. -/
theorem string_arr_volatile :
    (strArrOk #[] (arrOf (.mk (.int .char) { volatile := true } none) 3) #[]
        (arrOf (.mk (.int .char) { volatile := true } none) 3) #[97, 0] 2,
      strArrOk #[] (arrOf (arrOf chQ 3) 2 { volatile := true }) #[.element 0] (arrOf chQ 3) #[97, 0] 2,
      strArrOk #[] (arrOf (arrOf chQ 3) 2) #[.element 0] (arrOf chQ 3) #[97, 0] 2) = (false, false, true) := by
  decide +kernel

/-- `strArrOk` refuses elements of a kind outside the slice (`__int128`). -/
theorem string_arr_kind :
    (strArrOk #[] (arrOf (.mk (.int .int128) {} none) 2) #[] (arrOf (.mk (.int .int128) {} none) 2) #[97, 0] 2,
      strArrOk #[] (arrOf (.mk (.int .int) {} none) 2) #[] (arrOf (.mk (.int .int) {} none) 2) #[97, 0] 2) =
      (false, true) := by
  decide +kernel

/-- A string step whose path names no subobject (a member of `char[3]`),
or a member that does not fit in its object (an `initFits` test on a
synthetic layout: a structure of 2 bytes with a `char[3]` member, which
no C layout gives, C17 6.7.2.1p15, 6.5.3.4p4), is refused,
each with its own reason, though its units and count are valid. -/
private def shortS : Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "a", type := arrOf chQ 3, offset := 0, align := 1 }],
    size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false }

#guard ((check (withS (arrOf chQ 3) #[.string #[.member 0 0] #[97, 0] 2])).toList.filter (·.id == "slice.init")).map (·.message) =
  ["an initialiser of this subobject is outside the slice"]
#guard ((check { withS (.mk (.composite 0) {} none) #[.string #[.member 0 0] #[97, 0] 2] with
    composites := #[shortS] }).toList.filter (·.id == "slice.init")).map (·.message) =
  ["a string initialiser of a destination of type 'array of char' that does not fit in its object is outside the slice"]

/-- A string step into a row of an array of arrays is refused by
`compInitStep` itself (`rowsOnPath`), though `strArrOk` admits the row;
the same step into a one-dimensional array is accepted. -/
theorem string_init_rows :
    (idsOf (compInitStep #[] #[] #[] (at_ "t.c") (arrOf (arrOf chQ 3) 2) (.string #[.element 0] #[97, 0] 2)).rejections,
      idsOf (compInitStep #[] #[] #[] (at_ "t.c") (arrOf chQ 3) (.string #[] #[97, 0] 2)).rejections) =
      (["slice.init"], []) := by
  decide +kernel

-- A path through the rows that names no subobject (row 2 of a
-- `char[2][3]`) gets the missing-subobject reason, and a valid row the
-- row reason.
#guard ((compInitStep #[] #[] #[] (at_ "t.c") (arrOf (arrOf chQ 3) 2) (.string #[.element 2] #[97, 0] 2)).rejections.toList.map
    (·.message), (compInitStep #[] #[] #[] (at_ "t.c") (arrOf (arrOf chQ 3) 2) (.string #[.element 0] #[97, 0] 2)).rejections.toList.map
    (·.message)) =
  (["an initialiser of this subobject is outside the slice"],
   ["a string initialiser into or through an array of arrays is outside the slice"])

/-- A static array's typed string initialiser node (`StaticInit.string`)
is accepted. -/
theorem static_string_init_accepted :
    idsOf (checkStaticInit #[] (at_ "t.c") (.string #[104, 105, 0])).rejections = [] := by
  decide +kernel

/-! `switch`, `case` and `default` (C17 6.8.4.2, milestone 4) are in the
slice; the controlling expression and the body are checked; and a
`switch` one of whose labels is past the initialisation of an object in
whose scope the label is (in the same block or one around it inside the
body) is refused (`slice.jump-init`): the jump would bypass the
initialiser. A label before the initialisation, one past a block whose
object's scope has ended, and the labels of a nested `switch` (which
`casePastInit` checks for that `switch`) are accepted. -/

/-- `int x = 0;` -/
private def initX : Stmt := .init "x" #[.store #[] i0]

theorem switch_accepted :
    (idsOf (check (inBody #[.switch i0 (.block #["x"] #[.case 1 1 .null, initX, .break, .null])])),
      idsOf (check (inBody #[.switch i0 (.block #[] #[.block #["x"] #[initX], .case 1 3 .break, .default .break])])),
      idsOf (check (inBody #[.switch i0 (.block #["x"] #[initX, .switch i0 (.default .break)])]))) =
      ([], [], []) := by
  decide +kernel

theorem switch_parts_checked :
    (idsOf (check (inBody #[.switch ld0 .null])), idsOf (check (inBody #[.switch i0 (.default (.expr ld0))]))) =
      (["slice.type"], ["slice.type"]) := by
  decide +kernel

theorem switch_past_init_rejected :
    (idsOf (check (inBody #[.switch i0 (.block #["x"] #[initX, .case 1 1 .break])])),
      idsOf (check (inBody #[.switch i0 (.block #["x"] #[initX, .block #[] #[.default .break]])])),
      idsOf (check (inBody #[.switch i0 (.block #["x"] #[initX, .while i0 (.case 1 1 .break)])]))) =
      (["slice.jump-init"], ["slice.jump-init"], ["slice.jump-init"]) := by
  decide +kernel

/-! Labels and `goto` (C17 6.8.6.1, milestone 4) are in the slice
(`checkGotos`). Accepted: a forward and a backward jump, a jump into a
block past a declaration without an initialiser, out of a block, back
past an initialisation it is already past, and forward inside a block
with an object that has no initialisation. Refused: a `goto` with
no label (`slice.goto`), a label defined twice (`slice.goto`), a jump
into an object's scope past its initialisation, also from before the
initialisation in the same block, or into a loop body
(`slice.jump-init`), and a jump back inside a block with an object that
has no initialisation (`slice.goto-back`, C17 6.8p3). -/

/-- `int x;`: a declaration without an initialiser, an `init` with no
steps (lean-c-frontend `docs/AST.md`, `Stmt.init`). -/
private def declX : Stmt := .init "x" #[]

theorem goto_accepted :
    (idsOf (check (inBody #[.goto "L", .label "L" .null])),
      idsOf (check (inBody #[.label "L" .null, .ite i0 (.goto "L") .null])),
      idsOf (check (inBody #[.goto "L", .block #["x"] #[.label "L" .null]])),
      idsOf (check (inBody #[.block #["x"] #[initX, .goto "L"], .label "L" .null])),
      idsOf (check (inBody #[.block #["x"] #[initX, .label "L" .null, .goto "L"]])),
      idsOf (check (inBody #[.block #["x"] #[.goto "L", .label "L" .null]]))) =
      ([], [], [], [], [], []) := by
  decide +kernel

/-- A jump back that does not reach a declaration without an initialiser
again is accepted: its label is past the declaration (COM_Parse's
`skipwhite` in Quake, C17 6.8p3), or the jump leaves the declaration's
block (a new instance next time, 6.2.4p6), also back into the same
block from a nested one; a labelled declaration counts as one
(`declNames`, `uninitNames`). -/
theorem goto_back_past_decl_accepted :
    (idsOf (check (inBody #[.block #["x"] #[declX, .label "L" .null, .goto "L"]])),
      idsOf (check (inBody #[.block #["x"] #[declX, .label "L" (.ite i0 (.goto "L") .null)]])),
      idsOf (check (inBody #[.block #[] #[.label "L" .null, .block #["x"] #[declX, .goto "L"]]])),
      idsOf (check (inBody #[.block #["x"] #[declX, .label "L" .null, .block #[] #[.goto "L"]]])),
      idsOf (check (inBody #[.block #["x"] #[.label "M" declX, .label "L" .null, .goto "L"]]))) =
      ([], [], [], [], []) := by
  decide +kernel

/-- A jump back to before a declaration without an initialiser, in its
block, is refused: the jump reaches the declaration again (C17 6.8p3),
also from a nested block, and across a second declaration past the
label (`goto_back_to_decl_nested_rejected`: from an `if` arm or a loop
body, and across a labelled declaration); and so is
one back inside a block with an object that has no declaration among
its items (`.block #["x"] #[]`), whose place is not known. -/
theorem goto_back_to_decl_rejected :
    (idsOf (check (inBody #[.block #["x"] #[.label "L" .null, declX, .goto "L"]])),
      idsOf (check (inBody #[.block #["x"] #[.label "L" .null, declX, .block #[] #[.goto "L"]]])),
      idsOf (check (inBody #[.block #["x", "y"] #[declX, .label "L" .null, .init "y" #[], .goto "L"]])),
      idsOf (check (inBody #[.block #["x", "y"] #[.init "y" #[], .label "L" .null, .goto "L"]]))) =
      (["slice.goto-back"], ["slice.goto-back"], ["slice.goto-back"], ["slice.goto-back"]) := by
  decide +kernel

/-- As `goto_back_to_decl_rejected`, with the `goto` in an `if` arm or a
loop body, and across a labelled declaration; refused by source order
even where the `goto` is never executed (`i0`). -/
theorem goto_back_to_decl_nested_rejected :
    (idsOf (check (inBody #[.block #["x"] #[.label "L" .null, declX, .ite i0 (.goto "L") .null]])),
      idsOf (check (inBody #[.block #["x"] #[.label "L" .null, .label "M" declX, .goto "L"]])),
      idsOf (check (inBody #[.block #["x"] #[.label "L" .null, declX, .while i0 (.goto "L")]]))) =
      (["slice.goto-back"], ["slice.goto-back"], ["slice.goto-back"]) := by
  decide +kernel

theorem goto_rejected :
    (idsOf (check (inBody #[.goto "M", .label "L" .null])),
      idsOf (check (inBody #[.label "L" .null, .label "L" .null])),
      idsOf (check (inBody #[.goto "L", .block #["x"] #[initX, .label "L" .null]])),
      idsOf (check (inBody #[.block #["x"] #[.goto "L", initX, .label "L" .null]])),
      idsOf (check (inBody #[.block #["x"] #[initX, .while i0 (.label "L" .null)], .goto "L"])),
      idsOf (check (inBody #[.block #["x"] #[.label "L" .null, .goto "L"]]))) =
      (["slice.goto"], ["slice.goto"], ["slice.jump-init"], ["slice.jump-init"], ["slice.jump-init"],
        ["slice.goto-back"]) := by
  decide +kernel

/-! A backward jump over the initialisation of a structure, union or
array whose block stays would run that initialiser again on the same
object, which the semantics zeroes (or takes in member order) first
while the initialiser may read it; it is refused (`slice.goto-reinit`,
PR 76's first review). A scalar's initialisation, one the label is
already past, and one in a block the jump leaves (a new object next
time) are accepted. -/

/-- `int x[2];` -/
private def arrX : LocalVar :=
  { name := "x", type := .mk (.array intQ (.fixed 2)) {} none, align := 4, loc := at_ "t.c" }

/-- `x = {0, 0}` -/
private def initArrX : Stmt := .init "x" #[.store #[.element 0] i0, .store #[.element 1] i0]

private def withLocals (ls : Array LocalVar) (ss : Array Stmt) : Program :=
  unit #[mkFn "f" "t.c" .external [] ls (.block #[] (ss.push (.ret (some i0))))]

private def gotoIds (agg : List String) (body : Stmt) : List String :=
  (checkGotos (at_ "t.c") agg body).rejections.toList.map (·.id)

theorem goto_reinit_rejected :
    (idsOf (check (withLocals #[arrX] #[.block #["x"] #[.label "L" .null, initArrX, .goto "L"]])),
      gotoIds ["x"] (.block #["x"] #[.label "L" .null, initX, .goto "L"]),
      gotoIds ["x"] (.block #["x"] #[.label "L" .null, initX, .block #[] #[.goto "L"]])) =
      (["slice.goto-reinit"], ["slice.goto-reinit"], ["slice.goto-reinit"]) := by
  decide +kernel

theorem goto_reinit_accepted :
    (idsOf (check (withLocals #[arrX] #[.block #["x"] #[initArrX, .label "L" .null, .goto "L"]])),
      idsOf (check (withLocals #[] #[.block #["x"] #[.label "L" .null, initX, .goto "L"]])),
      gotoIds ["x"] (.block #["x"] #[initX, .label "L" .null, .goto "L"]),
      gotoIds ["x"] (.block #[] #[.label "L" .null, .block #["x"] #[initX, .goto "L"]]),
      gotoIds [] (.block #["x"] #[.label "L" .null, initX, .goto "L"])) =
      ([], [], [], [], []) := by
  decide +kernel

/-! Issue #78: a function body with no label and no `goto` skips the
jump analysis (`checkGotos`), whose jump sites cost time quadratic in
the initialised objects. `hasJumps` finds a label or `goto` under every
statement, inside a `switch`, a loop or an `if` arm too; with none, the
result is `ok` by the skip alone (`checkGotos_skip`, for every body), as
for 3000 initialised objects in nested blocks. -/

theorem hasJumps_found :
    (hasJumps (.block #["x"] #[initX, initX, .ret (some i0)]),
      hasJumps (.block #[] #[.while i0 (.goto "L")]),
      hasJumps (.switch i0 (.block #[] #[.case 1 1 (.label "L" .null)])),
      hasJumps (.ite i0 .null (.block #[] #[.default (.goto "L")])),
      hasJumps (.for none none (.doWhile (.label "L" .null) i0) .none),
      hasJumps (.label "L" .null)) =
      (false, true, true, true, true, true) := by
  decide +kernel

theorem checkGotos_skip (loc : SrcPos) (agg : List String) (body : Stmt) (h : hasJumps body = false) :
    checkGotos loc agg body = ok := by
  simp [checkGotos, h]

/-- 3000 initialised objects, in 30 blocks of 100 distinct locals, each
with its own initialiser (issue #87: not one local initialised 100 times
per block), and no jump. -/
private def manyInits : Stmt :=
  .block #[] ((List.range 30).toArray.map fun b =>
    let names := (List.range 100).toArray.map fun i => s!"x{b}_{i}"
    .block names (names.map fun x => .init x #[.store #[] i0]))

theorem checkGotos_many_inits : checkGotos (at_ "t.c") [] manyInits = ok :=
  checkGotos_skip _ _ _ (by decide +kernel)

theorem range_temp_rejected :
    idsOf (check (unit #[mkFn "f" "t.c" .external []
      #[{ name := "__range.0", type := intQ, align := 4, loc := at_ "t.c" }] ret0])) =
    ["slice.range"] := by
  decide +kernel

/-- A definition of `int cb(Q p)`, in a unit whose composite 0 has the
tag `tag` (incomplete). -/
private def covUnit (tag : String) (q : QualType) : Program × FunctionDecl :=
  let v : LocalVar := { name := "p", type := q, align := 8, loc := at_ "t.c" }
  let p : Param := { var := v, incoming := q }
  let f : FunctionDecl := { (mkFn "cb" "t.c" .external [q] #[] ret0) with
    body := some { params := #[p], locals := #[], body := ret0 } }
  let c : Composite :=
    { tag := some tag, isUnion := false, members := #[], size := 0, align := 1, complete := false,
      hasFlexibleArray := false, packed := false }
  ({ (unit #[f]) with composites := #[c] }, f)

private def vaQ : QualType := .mk (.pointer (.mk (.composite 0) {} none)) {} none

/-- **A definition outside the ABI relation's domain is refused**
(`slice.abi`, `C.DefCovered`, decision 50): a `va_list` parameter, a
pointer to the built-in `__va_list_tag` (composite 0). -/
theorem valist_param_rejected :
    idsOf (checkCovered (covUnit "__va_list_tag" vaQ).1 (covUnit "__va_list_tag" vaQ).2).rejections = ["slice.abi"] := by
  decide +kernel

/-- The intake's decision runs it on every definition. -/
theorem valist_param_check :
    "slice.abi" ∈ idsOf (check (covUnit "__va_list_tag" vaQ).1) := by
  decide +kernel

/-- A pointer to a structure of another tag is covered. -/
theorem struct_ptr_param_covered :
    idsOf (checkCovered (covUnit "S" vaQ).1 (covUnit "S" vaQ).2).rejections = [] := by
  decide +kernel

theorem user_range_name_accepted :
    idsOf (check (unit #[mkFn "f" "t.c" .external []
      #[{ name := "__range.0", source := "__range", type := intQ, align := 4, loc := at_ "t.c" }] ret0])) =
    [] := by
  decide +kernel

/-- `i`, read: a replicated range value. -/
private def readI : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "i")) intQ .lvalue (at_ "t.c")) false false []) intQ .rvalue (at_ "t.c")

/-- Two stores of one read of `i`, at one position, and two of a constant. -/
private def twoReads : List InitStep := [.store #[.element 0] readI, .store #[.element 1] readI]
private def twoConsts : List InitStep := [.store #[.element 0] i0, .store #[.element 1] i0]

/-- Sorting two equal positions gives them back (`List.mergeSort` is
well-founded recursion, which the kernel does not reduce: its
permutation lemma instead). -/
private theorem sort_two (p : SrcPos) (le : SrcPos → SrcPos → Bool) : [p, p].mergeSort le = [p, p] :=
  (List.perm_replicate (n := 2) (a := p)).mp (List.mergeSort_perm [p, p] le)

theorem range_replicated_rejected :
    (idsOf (checkStmt #[] (at_ "t.c") (.init "a" twoReads.toArray)).rejections,
      idsOf (checkStmt #[] (at_ "t.c") (.init "a" twoConsts.toArray)).rejections) =
    (["slice.range"], []) := by
  have hr : replicatedAt? twoReads = some (at_ "t.c") := by
    unfold replicatedAt?
    rw [show twoReads.filterMap _ = [at_ "t.c", at_ "t.c"] from rfl]; dsimp only; rw [sort_two]; rfl
  have hc : replicatedAt? twoConsts = none := by
    unfold replicatedAt?
    rw [show twoConsts.filterMap _ = [] from rfl]; dsimp only; rw [List.mergeSort_nil]; rfl
  simp only [checkStmt, checkReplicated, hr, hc]
  decide +kernel

/-- `i` read at byte offset `o`. -/
private def readAt (o : Nat) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "i")) intQ .lvalue (at_ "t.c")) false false []) intQ .rvalue
    { file := "t.c", line := 1, col := o, offset := o }
/-- The constant 0 at byte offset `o`. -/
private def zeroAt (o : Nat) : Expr := .mk (.intConst 0) intQ .rvalue { file := "t.c", line := 1, col := o, offset := o }

/-- Element 1's read written before element 0's (`{[1] = i, [0] = i}`)
is refused, as is a range's replicated value repeated after a later one
(`{[0 ... 1].x = i, [0].y = i}`'s offsets: element 1's `x` is written
after `p[0].y` in layout order, before it in list order); in order, or
with constants out of order, accepted. -/
theorem init_order_rejected :
    (idsOf (checkInitOrder "a" #[.store #[.element 0] (readAt 9), .store #[.element 1] (readAt 5)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 0] (readAt 5), .store #[.element 1] (readAt 9)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 0] (zeroAt 9), .store #[.element 1] (zeroAt 5)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 0] (readAt 5), .store #[.element 1] (readAt 9),
        .store #[.element 2] (readAt 5)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 0] (readAt 5), .store #[.element 1] (readAt 5)]).rejections) =
    (["slice.init-order"], [], [], ["slice.init-order"], []) := by
  decide +kernel

/-- The steps come in initialiser-list order (lean-c-frontend#166), and
the check compares the source order of the values with the layout order
of their subobjects (`layoutStores`): `{[1] = …, [0] = …}`, written in
that order, is out of layout order (refused); `{[0].y = …, [1].x = …}`
and `{[0].x = …, [0].y = …}` are in it (an earlier element before a
later one whatever their members, and members of one element in their
order); `{[1].x = …, [0].y = …}` is not. The sort is stable: two stores
of one element keep their list order, also when another store comes
between them (positions 9, 20, 15: in layout order 9, 15, 20). -/
theorem init_order_list_steps :
    (idsOf (checkInitOrder "a" #[.store #[.element 1] (readAt 5), .store #[.element 0] (readAt 9)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 0, .member 0 1] (readAt 5),
        .store #[.element 1, .member 0 0] (readAt 9)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 0, .member 0 0] (readAt 5),
        .store #[.element 0, .member 0 1] (readAt 9)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 1, .member 0 0] (readAt 5),
        .store #[.element 0, .member 0 1] (readAt 9)]).rejections,
      idsOf (checkInitOrder "a" #[.store #[.element 0] (readAt 9), .store #[.element 1] (readAt 20),
        .store #[.element 0] (readAt 15)]).rejections) =
    (["slice.init-order"], [], [], ["slice.init-order"], []) := by
  decide +kernel

/-- The floating constant 1.0 at byte offset `o`. -/
private def oneAt (o : Nat) : Expr :=
  .mk (.floatConst (.binary64 0x3FF0000000000000)) dblQ .rvalue { file := "t.c", line := 1, col := o, offset := o }

/-- Floating constants read nothing (`Expr.readsNothing`): out of layout
order, accepted. -/
theorem init_order_float_consts :
    idsOf (checkInitOrder "a" #[.store #[.element 0] (oneAt 9), .store #[.element 1] (oneAt 5)]).rejections = [] := by
  decide +kernel

/-- `(s.x = 9, 2)` at byte offset 5: a value with a side effect that
names `s`. -/
private def setS : Expr :=
  .mk (.comma (.mk (.assign (.mk (.member (.mk (.var (.local "s")) intQ .lvalue (at_ "t.c")) 0 0) intQ .lvalue (at_ "t.c"))
      i0) intQ .rvalue (at_ "t.c")) (zeroAt 6)) intQ .rvalue { file := "t.c", line := 1, col := 5, offset := 5 }

/-- `set(&s)` at byte offset 5: a call (a side effect) whose argument
names `s`. -/
private def callS : Expr :=
  .mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "set")) intQ .lvalue (at_ "t.c")) false false []) intQ .rvalue
      (at_ "t.c")) #[.mk (.addrOf (.mk (.var (.local "s")) intQ .lvalue (at_ "t.c"))) intQ .rvalue (at_ "t.c")]
    (.mk intQ [] false true) false) intQ .rvalue { file := "t.c", line := 1, col := 5, offset := 5 }

/-- A value with a side effect naming the structure `s` is refused
(`compSelfUseAt?`: a compound literal of its type looks the same), with
or without a zero or string step, as is a call given `s`'s address; the
same `setS` initialising another object `t` is accepted (`int a[4] =
{f()};`: no value can reach the zero steps). The zero and string check
alone is `init_order_steps_rejected`'s. -/
theorem init_order_names_rejected :
    (idsOf (checkInitOrder "s" #[.store #[.member 0 0] (oneAt 1), .zero #[.member 0 1], .store #[.member 0 2] setS]).rejections,
      idsOf (checkInitOrder "s" #[.store #[.member 0 0] (oneAt 1), .store #[.member 0 2] setS, .string #[.member 0 1] #[97, 98] 2]).rejections,
      idsOf (checkInitOrder "t" #[.zero #[.member 0 0], .store #[.member 0 1] setS]).rejections,
      idsOf (checkInitOrder "s" #[.store #[.member 0 0] (oneAt 1), .store #[.member 0 1] setS]).rejections,
      idsOf (checkInitOrder "s" #[.zero #[.member 0 0], .store #[.member 0 1] callS]).rejections) =
    (["slice.init-order"], ["slice.init-order"], [], ["slice.init-order"], ["slice.init-order"]) := by
  decide +kernel

/-- In an array of scalars, a value writing a stored element beside a
zero step (an element left out) is refused by the zero and string check
alone (`selfReadAt?` accepts the write), and so is one beside a
string step; with neither it is accepted. -/
theorem init_order_steps_rejected : True := by
  run_tac do
    let r := ["int f(void) { int a[3] = {1, (a[0] = 9, 2)}; return a[0]; }",
      "int f(void) { int a[4] = {1, (a[0] = 9, 2), [3] = 4}; return a[0]; }"].map ids?
    unless r.all (· == some ["slice.init-order"]) do throwError m!"got {repr r}"
    let c := ids? "int f(void) { int a[2] = {1, (a[0] = 9, 2)}; return a[0]; }"
    unless c == some [] do throwError m!"control: got {repr c}"
    -- A string step, with element paths only (the initialisation into
    -- the array of arrays also gets `slice.init`, for each step): the
    -- zero-or-string diagnostic.
    let ms := (elab? "int f(void) { char m[2][2] = {{1, (m[0][0] = 9, 2)}, \"x\"}; return m[0][1]; }").map fun p =>
      (check p).toList.filter (·.id == "slice.init-order") |>.map (·.message)
    unless ms.map (fun l => l.length == 1 && l.all (fun m => (m.splitOn "zero or string step").length > 1)) == some true do
      throwError m!"string step: got {repr ms}"
  trivial

/-- An address in the object that may be undefined (an addition, or `&`
of a subscript, past one past the end of a fixed-length array, or an index
whose conversions change it: `(unsigned int)(signed char)255` is
4294967295), after a call that may end the execution (`first()`
trapping): accepted, as within the array. Since lean-c-frontend's
decision 56 (lean-c-frontend#318) the frontend evaluates it in place,
after `first()`, as GCC (`-O0`) does: before, it hoisted the value before
`first()`, and the intake refused the addresses that may be undefined.
If `first()` returns, an out-of-bounds address (`s.a + 3`, `&s.a[3]`)
is undefined in every order C17 6.7.9p23 allows (6.5.6p8; `s.a + 2`,
`&s.a[2]` and `&s.a[1]` are defined controls); if it ends the execution, list order is
defined where C17 also allows the addition first (docs/C-SEMANTICS.md,
c17-39). The elaborated initialiser keeps each value in its own store:
no local besides `s`. -/
theorem inplace_address_accepted : True := by
  run_tac do
    let pre := "int first(void); struct S { int a[2]; int *p; }; int f(void) { struct S s = {{first(), 0}, "
    let pre256 := "int first(void); struct S { int a[256]; int *p; }; int f(void) { struct S s = {{first(), 0}, "
    let w := ["s.a + (unsigned int)(signed char)255", "&s.a[(unsigned int)(signed char)255]", "s.a + 255",
      "&s.a[255]"].map fun v => ids? (pre256 ++ v ++ "}; return s.a[0]; }")
    unless w == [some [], some [], some [], some []] do
      throwError m!"conversions: got {repr w}"
    let r := ["s.a + 3", "&s.a[3]", "s.a + 2", "&s.a[2]", "&s.a[1]",
      "s.a + (long)1"].map fun v => ids? (pre ++ v ++ "}; return s.a[0]; }")
    unless r == [some [], some [], some [], some [], some [], some []] do
      throwError m!"got {repr r}"
    let locals := (elab? (pre ++ "s.a + 3}; return s.a[0]; }")).map fun p =>
      p.functions.toList.flatMap fun f => match f.body with
        | some b => b.locals.toList.map (·.name)
        | none => []
    unless locals == some ["s"] do throwError m!"locals: got {repr locals}"
    -- The steps of `s`: `first()` is stored first, the address last.
    let kinds := (elab? (pre ++ "s.a + 3}; return s.a[0]; }")).map fun p =>
      p.functions.toList.flatMap fun f => match f.body with
        | some { body := .block _ ss, .. } => ss.toList.flatMap fun
            | .init "s" st => st.toList.filterMap fun
                | .store _ (.mk (.call ..) _ _ _) => some "call"
                | .store _ (.mk (.ptrAdd ..) _ _ _) => some "add"
                | .store _ _ => some "other"
                | _ => none
            | _ => []
        | _ => []
    unless kinds == some ["call", "other", "add"] do throwError m!"store order: got {repr kinds}"
  trivial

/-- A C local named `__initv` that shadows another, which the frontend
renames `__initv.N`, the name its hoisted temporaries had before
lean-c-frontend's decision 56: an ordinary local now, read as any other
(the same initialiser with the locals named `normal` gets the same
verdict, refused as out of layout order). -/
theorem user_initv_ordinary : True := by
  run_tac do
    let a := ids? "int f(int __initv) { { int __initv = 7; int a[2] = {[1] = __initv, [0] = 0}; return a[1]; } }"
    let b := ids? "int f(int normal) { { int normal = 7; int a[2] = {[1] = normal, [0] = 0}; return a[1]; } }"
    let c := ids? "int f(int __initv) { return __initv; }"
    -- A shadowed `__initv` with no other reason for refusal: main refused
    -- it by its name (`isUserInitvName`).
    let d := ids? "int f(int __initv) { { int __initv = 7; return __initv; } }"
    unless (a, b, c, d) == (some ["slice.init-order"], some ["slice.init-order"], some [], some []) do
      throwError m!"got {repr (a, b, c, d)}"
  trivial

theorem fun_align_rejected :
    idsOf (check (unit #[mkFn "f" "t.c" .external [] #[] ret0 (some 64)])) = ["slice.align"] := by
  decide +kernel

/-- An internal helper outside the slice (a `long double` parameter) in a
system header. -/
private def helper : FunctionDecl := mkFn "h" "/usr/include/m.h" .internal [ldQ] #[] ret0
private def sysM (f : String) : Bool := f == "/usr/include/m.h"

theorem unused_helper_pruned :
    idsOf (intake sysM (unit #[helper, mkFn "f" "t.c" .external [] #[] ret0])).2 = [] := by
  decide +kernel

/-- A header helper that evaluates the literal `.str.h.0` (`"a"`). -/
private def strHelper : FunctionDecl :=
  mkFn "h" "/usr/include/m.h" .internal [] #[] (.block #[] #[.expr (.mk (.stringLit ".str.h.0")
    (.mk (.array (.mk (.int .char) {} none) (.fixed 2)) {} none) .lvalue (at_ "/usr/include/m.h")), .ret none])

private def strUnit (f : FunctionDecl) : Program :=
  { unit #[strHelper, f] with strings := #[{ symbol := ".str.h.0", elem := .char, units := #[97, 0] }] }

/-- `prune` removes the literal of the helper it removes (so the unit has
none, and is in the slice), and keeps it with the helper. -/
theorem unused_helper_string_pruned :
    (idsOf (intake sysM (strUnit (mkFn "f" "t.c" .external [] #[] ret0))).2,
      (intake sysM (strUnit (mkFn "f" "t.c" .external [] #[] ret0))).1.strings.size) = ([], 0) := by
  decide +kernel

theorem used_helper_string_kept :
    ((intake sysM (strUnit (mkFn "f" "t.c" .external [] #[] (retCall "h")))).1.strings.size,
      (idsOf (intake sysM (strUnit (mkFn "f" "t.c" .external [] #[] (retCall "h")))).2).contains
        "slice.string") = (1, false) := by
  decide +kernel

theorem used_helper_kept :
    idsOf (intake sysM (unit #[helper, mkFn "f" "t.c" .external [] #[] (retCall "h")])).2 =
    ["slice.type"] := by
  decide +kernel

theorem helper_via_helper_kept :
    idsOf (intake sysM (unit #[helper, mkFn "w" "/usr/include/m.h" .internal [] #[] (retCall "h"),
      mkFn "f" "t.c" .external [] #[] (retCall "w")])).2 = ["slice.type"] := by
  decide +kernel

theorem user_static_checked :
    idsOf (intake sysM (unit #[{ helper with loc := at_ "t.c" }, mkFn "f" "t.c" .external [] #[] ret0])).2 =
    ["slice.type"] := by
  decide +kernel

/-- An unused helper and an unused static object of a system header with
`__attribute__((used))` (issue #132's follow-up), or the object in a
`section`: GCC emits them, and a section may reach them, so `prune` keeps
them, and the slice checks them (their types and their
attribute are outside it) rather than the object leaving them out. -/
theorem used_attr_helper_kept :
    idsOf (intake sysM (unit #[{ helper with attrs := { used := true } }, mkFn "f" "t.c" .external [] #[] ret0])).2 =
    ["slice.type", "slice.attribute"] := by
  decide +kernel

private def usedObj : GlobalVar :=
  { name := "o", symbol := "o", type := ldQ, linkage := .internal, status := .tentative, threadLocal := false,
    align := 8, attrs := { used := true }, loc := at_ "/usr/include/m.h" }

theorem used_attr_object_kept :
    (intake sysM { unit #[mkFn "f" "t.c" .external [] #[] ret0] with globals := #[usedObj] }).1.globals.size = 1 ∧
    (idsOf (intake sysM { unit #[mkFn "f" "t.c" .external [] #[] ret0] with globals := #[usedObj] }).2).contains
      "slice.type" = true ∧
    (intake sysM { unit #[mkFn "f" "t.c" .external [] #[] ret0] with
      globals := #[{ usedObj with attrs := { sectionName := some ".init_array" } }] }).1.globals.size = 1 ∧
    (intake sysM { unit #[mkFn "f" "t.c" .external [] #[] ret0] with
      globals := #[{ usedObj with attrs := {} }] }).1.globals.size = 0 := by
  decide +kernel

theorem external_header_def_checked :
    idsOf (intake sysM (unit #[mkFn "e" "/usr/include/m.h" .external [ldQ] #[] ret0,
      mkFn "f" "t.c" .external [] #[] ret0])).2 = ["slice.type"] := by
  decide +kernel

/-! A function with internal linkage that the unit uses must be defined
(`checkStaticDecl`, C17 6.9p3; integration round 3); an unused static
prototype is accepted (PR 21's third review: `C.usedSyms`, as
`Lower.unit`). -/

#guard ids? "static int f(void); int g(void) { return f(); }" == some ["slice.static"]
#guard ids? "static int f(void); int g(void) { return 1; }" == some []
#guard ids? "static int unused(void); int main(void) { return 0; }" == some []
#guard ids? "static int f(void); static int f(void) { return 0; } int g(void) { return f(); }" == some []
#guard ids? "int f(void); int g(void) { return 1; }" == some []

-- A static forward declaration, a use, then the definition: the frontend
-- gives one function with its body (tests/intake/accept/staticfwd.c).
#guard ids? "static int g(void); int f(void) { return g(); } static int g(void) { return 1; }" == some []
#guard (elab? "static int g(void); int f(void) { return g(); } static int g(void) { return 1; }").map
  (fun p => (p.functions.toList.filter (·.symbol == "g")).map (·.body.isSome)) == some [true]

/-- A static prototype without its definition. -/
private def staticProto : FunctionDecl :=
  { mkFn "s" "t.c" .internal [] #[] ret0 with body := none, definition := .none }

theorem static_undefined_rejected :
    idsOf (check (unit #[staticProto, mkFn "f" "t.c" .external [] #[] (retCall "s")])) = ["slice.static"] := by
  decide +kernel

/-- Unused, it is accepted. -/
theorem static_unused_accepted :
    idsOf (check (unit #[staticProto, mkFn "f" "t.c" .external [] #[] ret0])) = [] := by
  decide +kernel

/-- A static function without a body whose `definition` field claims one
(an AST the frontend never gives for an ordinary C17 declaration; a
GNU `alias` attribute can give one, which the slice rejects anyway; the
AST type admits it): no
symbol is emitted for it, so it is rejected like a prototype (lane T,
totality: emission's `callResolved` has no label to call). -/
theorem static_bodyless_rejected :
    idsOf (check (unit #[{ staticProto with definition := .external },
      mkFn "f" "t.c" .external [] #[] (retCall "s")])) = ["slice.static"] := by
  decide +kernel

theorem static_defined_accepted :
    idsOf (check (unit #[mkFn "s" "t.c" .internal [] #[] ret0, mkFn "f" "t.c" .external [] #[] (retCall "s")])) =
    [] := by
  decide +kernel

/-- The intake compiles what it checks: the unit it returns is the one
`check` ran on. -/
theorem intake_checks_its_unit (sys : String → Bool) (p : Program) :
    (intake sys p).2 = check (intake sys p).1 := rfl

/-! The first slice's symbol names (`Names`) and object sizes
(`Bounds`), the implementation limits under which every unit of the
intake compiles (`Main.TotalIntakeStatement`): kernel-checked tests, the
regression tests of their mutation checks. -/

private def unitG (gs : Array GlobalVar) (fs : Array FunctionDecl) : Program :=
  { unit fs with globals := gs }

private def namesOf (p : Program) : List String := idsOf (VerifiedCC.Frontend.Names.check p)
private def boundsOf (p : Program) : List String := idsOf (VerifiedCC.Frontend.Bounds.check p)

private def fnSym (sym : String) : FunctionDecl := { mkFn "f" "t.c" .external [] #[] ret0 with symbol := sym }

/-- A tentative definition of an object of type `ty`. -/
private def mkGlob (sym : String) (ty : QualType) (status : DefStatus := .tentative)
    (init : Option GlobalInit := none) : GlobalVar :=
  { name := sym, symbol := sym, type := ty, linkage := .external, status, threadLocal := false, align := 1,
    init, loc := at_ "t.c" }

private def charArr (n : Nat) : QualType := .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

-- The assembler's GOT symbol, a local label, a compiler label, a name
-- with a dot (an `__asm__` label), and two entities with one symbol.
theorem names_got_rejected : namesOf (unit #[fnSym "_GLOBAL_OFFSET_TABLE_"]) = ["names.symbol"] := by
  decide +kernel
theorem names_label_rejected : namesOf (unit #[fnSym ".Lx"]) = ["names.symbol"] := by
  decide +kernel
theorem names_vcc_rejected : namesOf (unit #[fnSym "__vcc_x"]) = ["names.symbol"] := by
  decide +kernel
theorem names_distinct_rejected : namesOf (unit #[fnSym "f", fnSym "f"]) = ["names.distinct"] := by
  decide +kernel
-- The address an initialiser takes is a symbol of the unit too.
theorem names_init_rejected :
    namesOf (unitG #[mkGlob "p" intQ .definition (some { typed := .zero, flat := #[.addr "__vcc_x" 0] })]
      #[]) = ["names.symbol"] := by
  decide +kernel
-- A string literal's address in a static initialiser: the unit's
-- literal's symbol (`.str.p.0`) is left to `Slice.stringsOk`
-- (`Names.isLit`); the same name with no such literal is checked.
theorem names_init_lit :
    namesOf { unitG #[mkGlob "p" intQ .definition (some { typed := .zero, flat := #[.addr ".str.p.0" 0] })] #[] with
      strings := #[{ symbol := ".str.p.0", elem := .char, units := #[104, 0] }] } = [] ∧
    namesOf (unitG #[mkGlob "p" intQ .definition (some { typed := .zero, flat := #[.addr ".str.p.0" 0] })]
      #[]) = ["names.symbol"] := by
  decide +kernel
-- An unused declaration is no symbol of the unit: its name is not checked.
theorem names_unused_decl_accepted :
    namesOf (unit #[{ fnSym ".Lx" with body := none, definition := .none }, fnSym "f"]) = [] := by
  decide +kernel
theorem names_ident_accepted : namesOf (unit #[fnSym "_f9", fnSym "g__vcc"]) = [] := by
  decide +kernel
#guard (elab? "int g __asm__(\".Lg\"); int f(void) { return g; }").map namesOf == some ["names.symbol"]
#guard (elab? "int f(void) __asm__(\"a.b\"); int f(void) { return 0; }").map namesOf == some ["names.symbol"]
#guard (elab? "int _GLOBAL_OFFSET_TABLE_(void) { return 0; }").map namesOf == some ["names.symbol"]
#guard (elab? "int g; int f(void) { return g; }").map namesOf == some []

-- A block-scope static object (`Names.blockStatic`): no linkage, a
-- definition, one block-scope `static` declaration, its symbol its
-- identifier, `.`, an owner that is an identifier, `.` and a decimal
-- number (lean-c-frontend#405), its identifier not `str`. Its symbol is
-- taken, as an object and as an address in an initialiser.
private def blockDecl (scope : DeclScope := .block) (storage : DeclStorage := .static) : DeclLoc :=
  { loc := at_ "t.c", scope, status := .definition, storage }
private def bstat (name sym : String) (linkage : Linkage := .none) (status : DefStatus := .definition)
    (decls : Array DeclLoc := #[blockDecl]) : GlobalVar :=
  let g := mkGlob sym intQ status (some { typed := .zero, flat := #[.zeros 4] })
  { g with name := name, linkage := linkage, declLocs := decls }
private def addrOf (sym : String) : GlobalVar :=
  let g := mkGlob "p.f.9" intQ .definition (some { typed := .zero, flat := #[.addr sym 0] })
  { g with name := "p", linkage := Linkage.none, declLocs := #[blockDecl] }
theorem names_block_static_accepted :
    [namesOf (unitG #[bstat "x" "x.f.0"] #[]), namesOf (unitG #[bstat "next" "next.main.123"] #[]),
      namesOf (unitG #[bstat "x" "x.f.0", addrOf "x.f.0"] #[]), namesOf (unitG #[bstat "str0" "str0.f.0"] #[]),
      namesOf (unitG #[bstat "st" "st._g9.1"] #[]), namesOf (unitG #[bstat "x" "x.f.00"] #[]),
      namesOf (unitG #[bstat "x" "x.str.0"] #[])] =
      List.replicate 7 [] := by
  decide +kernel
theorem names_block_static_rejected :
    [namesOf (unitG #[bstat "str" "str.f.0"] #[]),
      namesOf (unitG #[bstat "x" "y.f.0"] #[]),
      namesOf (unitG #[bstat "x" "x.f."] #[]),
      namesOf (unitG #[bstat "x" "x.f.0a"] #[]),
      namesOf (unitG #[bstat "x" "x.f.0.1"] #[]),
      namesOf (unitG #[bstat ".L" ".L.f.0"] #[]),
      namesOf (unitG #[bstat "x" "x.f.0" .internal] #[]),
      namesOf (unitG #[bstat "x" "x.f.0" .external] #[]),
      namesOf (unitG #[bstat "x" "x.f.0" .none .tentative] #[]),
      namesOf (unitG #[bstat "x" "x.f.0" .none .definition #[]] #[]),
      namesOf (unitG #[bstat "x" "x.f.0" .none .definition #[blockDecl .file]] #[]),
      namesOf (unitG #[bstat "x" "x.f.0" .none .definition #[blockDecl .block .none]] #[]),
      namesOf (unitG #[bstat "x" "x.f.0" .none .definition #[blockDecl, blockDecl]] #[]),
      namesOf (unitG #[bstat "_GLOBAL_OFFSET_TABLE_" "_GLOBAL_OFFSET_TABLE_.f.0"] #[]),
      namesOf (unitG #[bstat "__vcc_x" "__vcc_x.f.0"] #[]),
      namesOf (unitG #[bstat "x" "x.f.s0"] #[]),
      namesOf (unitG #[bstat "x" "x-0"] #[]),
      -- The frontend's other owned spellings: no owner, a later
      -- definition as the owner, an owner that is no identifier.
      namesOf (unitG #[bstat "x" "x.0"] #[]),
      namesOf (unitG #[bstat "x" "x.f.def1.0"] #[]),
      namesOf (unitG #[bstat "x" "x.1f.0"] #[]),
      namesOf (unitG #[bstat "x" "x..0"] #[])] =
      List.replicate 21 ["names.symbol"] := by
  decide +kernel
-- The address of a dotted name that is no block-scope static's is
-- refused; a static's symbol on two entities (two objects, or an object
-- and a function) is refused as not distinct.
theorem names_block_static_addr_rejected :
    (namesOf (unitG #[addrOf "x.f.0"] #[]), namesOf (unitG #[bstat "x" "x.f.0", bstat "x" "x.f.0"] #[]),
      namesOf (unitG #[bstat "x" "x.f.0"] #[fnSym "x.f.0"])) =
      (["names.symbol"], ["names.distinct"], ["names.distinct"]) := by
  decide +kernel
#guard (elab? "int f(void) { static int n = 1; return n++; }").map namesOf == some []
#guard (elab? "int f(void) { static int a; static int *p = &a; return *p; } int g(void) { static int a; return a; }").map namesOf == some []
#guard (elab? "int f(void) { static int str; return str; }").map namesOf == some ["names.symbol"]
#guard (elab? "static int str; int f(void) { return str; }").map namesOf == some []
#guard (elab? "int f(void) { static int next = 1; return next; } int g(void) { static int next = 2; return next; }").map
  (fun p => p.globals.toList.map (·.symbol)) == some ["next.f.0", "next.g.0"]
#guard (elab? "int g __asm__(\"x.0\"); int f(void) { return g; }").map namesOf == some ["names.symbol"]
#guard (elab? "static int g __asm__(\"x.0\"); int f(void) { return g; }").map namesOf == some ["names.symbol"]
#guard (elab? "int *p = (int[]){1, 2}; int f(void) { return p[1]; }").map namesOf == some ["names.symbol", "names.symbol"]

-- Objects of 2 ^ 62 bytes or more, by type or by initialiser.
theorem bounds_size_rejected : boundsOf (unitG #[mkGlob "a" (charArr (2 ^ 62))] #[]) = ["bounds.size"] := by
  decide +kernel
theorem bounds_size_accepted : boundsOf (unitG #[mkGlob "a" (charArr (2 ^ 62 - 1))] #[]) = [] := by
  decide +kernel
theorem bounds_init_rejected :
    boundsOf (unitG #[mkGlob "a" intQ .definition (some { typed := .zero, flat := #[.zeros (2 ^ 62)] })] #[]) =
      ["bounds.size"] := by
  decide +kernel
-- An object with a volatile part, an element's or the object's own: in
-- when the lowering admits its shape (`Bounds.volShape`, c-2c: an
-- integer, a pointer, a fixed array of them), refused otherwise (a
-- volatile `double`, an array of them), but not as an unused declaration.
theorem bounds_volatile_shapes :
    (boundsOf (unitG #[mkGlob "a" (.mk (.array (.mk (.int .int) { volatile := true } none) (.fixed 2)) {} none)] #[]),
      boundsOf (unitG #[mkGlob "b" (.mk (.int .int) { volatile := true } none)] #[]),
      boundsOf (unitG #[mkGlob "c" (.mk (.float .double) { volatile := true } none)] #[]),
      boundsOf (unitG #[mkGlob "d" (.mk (.array (.mk (.float .double) { volatile := true } none) (.fixed 2)) {} none)] #[]),
      boundsOf (unitG #[mkGlob "e" (.mk (.float .double) { volatile := true } none) .declaration] #[])) =
      ([], [], ["bounds.volatile"], ["bounds.volatile"], []) := by
  decide +kernel
/-- The storage-class keyword for a declaration that is not a
definition, spelt in two pieces (the whole token is reserved for the FFI
in Lean source, `scripts/audit.sh`). -/
private def declKw : String := "ext" ++ "ern"

-- From the source (the frontend's elaboration): a used external-linkage
-- declaration's volatile shape is checked, an unused one's is not; a
-- volatile pointer and an array of them are shapes the lowering admits
-- (the slice refuses them for their type, `Slice.volObjTy`).
#guard (elab? s!"{declKw} volatile double v; double f(void) \{ return v; }").map boundsOf == some ["bounds.volatile"]
#guard (elab? s!"{declKw} volatile double v; int f(void) \{ return 0; }").map boundsOf == some []
#guard (elab? "int x; int *volatile p = &x; int *volatile q[2]; int *f(void) { return q[1] ? p : q[0]; }").map boundsOf == some []

-- An unused declaration is no object of the unit: its size is not checked.
theorem bounds_unused_decl_accepted :
    boundsOf (unitG #[mkGlob "a" (charArr (2 ^ 62)) .declaration] #[]) = [] := by
  decide +kernel

/-- A declaration of a function of `n` parameters. -/
private def declN (n : Nat) : FunctionDecl :=
  { fnSym "g" with type := .mk intQ (List.replicate n intQ) false true, body := none, definition := .none }

/-- A unit whose initialiser takes the address of `d`. -/
private def usesDecl (d : FunctionDecl) :=
  unitG #[mkGlob "p" intQ .definition (some { typed := .zero, flat := #[.addr "g" 0] })] #[d]

-- A used declaration has at most 22 parameters (`Bounds.maxParams`, six
-- in registers and sixteen on the stack), even when it is never called
-- and only an initialiser takes its address (an AST whose flat items
-- name it; lane T, totality: `Lower.unit` keeps it in `decls`).
theorem bounds_used_decl_rejected : boundsOf (usesDecl (declN 23)) = ["bounds.params"] := by
  decide +kernel
theorem bounds_used_decl22_accepted : boundsOf (usesDecl (declN 22)) = [] := by
  decide +kernel
-- Seven, the first passed on the stack, are accepted.
theorem bounds_used_decl7_accepted : boundsOf (usesDecl (declN 7)) = [] := by
  decide +kernel
-- An unused one is no function of the unit.
theorem bounds_unused_decl23_accepted : boundsOf (unitG #[] #[declN 23]) = [] := by
  decide +kernel

/-- A used declaration of `ni` `int` and `nf` `double` parameters. -/
private def declMix (ni nf : Nat) : FunctionDecl :=
  { fnSym "g" with
    type := .mk intQ (List.replicate ni intQ ++ List.replicate nf dblQ) false true, body := none, definition := .none }
private def usesG (d : FunctionDecl) : Program :=
  unitG #[mkGlob "p" intQ .definition (some { typed := .zero, flat := #[.addr "g" 0] })] #[d]

/-- Parameters are bounded per register class (F16, #692's S2b2b): 22
`int` (six in registers, the rest on the stack) and eight `double` ones
pass, a 23rd `int` or a ninth `double` is `bounds.params`, and so are
fourteen `double`s that a total of 22 would not tell from six plus
eight. -/
theorem bounds_params_per_class :
    (boundsOf (usesG (declMix 22 8)), boundsOf (usesG (declMix 23 0)), boundsOf (usesG (declMix 0 9)),
      boundsOf (usesG (declMix 23 8)), boundsOf (usesG (declMix 0 14)), boundsOf (usesG (declMix 7 8))) =
      ([], ["bounds.params"], ["bounds.params"], ["bounds.params"], ["bounds.params"], []) := by
  decide +kernel

private def fltQ : QualType := .mk (.float .float) {} none
private def iptrQ : QualType := .mk (.pointer intQ) {} none

/-- A used declaration of `ni` `int`s, a pointer, and `nf` `float`s. -/
private def declPF (ni nf : Nat) : FunctionDecl :=
  { fnSym "g" with
    type := .mk intQ (List.replicate ni intQ ++ [iptrQ] ++ List.replicate nf fltQ) false true, body := none,
    definition := .none }

/-- `float` is of class SSE and a pointer of class INTEGER (`Slice.sseTy`):
21 `int`s, a pointer and eight `float`s pass; a 22nd `int` next to the
pointer, or a ninth `float`, is `bounds.params`. -/
theorem bounds_params_float_pointer :
    (boundsOf (usesG (declPF 21 8)), boundsOf (usesG (declPF 22 0)), boundsOf (usesG (declPF 0 9))) =
      ([], ["bounds.params"], ["bounds.params"]) := by
  decide +kernel

-- A function has internal or external linkage (C17 6.2.2): one without a
-- body and with no linkage (an AST the frontend never gives) is rejected
-- like a static prototype, since its symbol would be internal with no
-- definition; a defined one is accepted (lane T, totality: `callResolved`).
theorem nolink_bodyless_rejected :
    idsOf (check (unit #[{ staticProto with linkage := .none },
      mkFn "f" "t.c" .external [] #[] (retCall "s")])) = ["slice.static"] := by
  decide +kernel
theorem nolink_defined_accepted :
    idsOf (check (unit #[{ mkFn "s" "t.c" .internal [] #[] ret0 with linkage := .none },
      mkFn "f" "t.c" .external [] #[] (retCall "s")])) = [] := by
  decide +kernel

/-! ### The forms of lean-c-frontend's current AST outside the slice

Each new node, statement and flag of the frontend's AST is rejected with
a named reason, except `sizeof` and `_Alignof` of a type, which the
frontend folds to a constant (`C.Red.sizeofType`, `C.Red.alignofType`),
and pointer subtraction, in the slice since #706 (`ptr_diff_intake`). -/

/-- The `slice.type` messages of `check`, or `none` if elaboration failed. -/
private def sig? (src : String) : Option (List String) :=
  (elab? src).map fun p => ((check p).toList.filter (·.id == "slice.type")).map (·.message)

/-- The `slice.type` messages of `check` with their lines, or `none` if
elaboration failed. -/
private def sigAt? (src : String) : Option (List (String × Nat)) :=
  (elab? src).map fun p => ((check p).toList.filter (·.id == "slice.type")).map fun r =>
    (r.message, (r.loc.map (·.line)).getD 0)

/-- The rejection identifiers contain `id`. -/
private def has (id : String) (src : String) : Bool :=
  (ids? src).map (·.contains id) == some true

-- `sizeof` and `_Alignof` of a type are constants of the slice.
#guard ids? "int f(void) { return sizeof(long) + _Alignof(int); }" == some []
#guard ids? "struct s { int b : 3; }; int f(void) { return sizeof(struct s); }" == some []
-- Variable length arrays and variably modified types: the declaration,
-- `sizeof` of one and pointer arithmetic on a pointer to one.
#guard has "slice.vla" "int f(int n) { int a[n]; a[0] = 1; return a[0]; }"
-- A definition outside the ABI relation's domain (`DefCovered`, decision
-- 50): a `va_list` parameter. A pointer to a structure of the program's
-- own named `__va_list_tag` is an ordinary parameter.
#guard ids? "typedef __builtin_va_list va_list; int cb(va_list ap) { return 0; }" == some ["slice.abi"]
-- A variadic definition is checked at its named-parameter type
-- (`Slice.namedType`, varargs-defs PR 1a): covered named parameters are in
-- the slice, and a `va_list` named parameter is refused as a
-- non-variadic definition's is.
#guard ids? "int f(int x, ...) { return x; }" == some []
#guard ids? "typedef __builtin_va_list va_list; int cb(va_list ap, ...) { return 0; }" == some ["slice.abi"]
#guard ids? "struct __va_list_tag { int x; }; int cb(struct __va_list_tag *p) { return 0; }" == some []
#guard has "slice.vla" "int f(int n) { return sizeof(int[n]); }"
-- The frontend's dedicated VLA nodes (lean-c-frontend 2ea5ed2):
-- `vlaBoundExpr` for a VLA type name in an expression, and the
-- read-modify-writes `vmPtrCompoundAssign` and `vmPtrIncDec` of a pointer
-- to a VLA type, refused under `slice.vla`, as every VLA construct (their
-- rules: `Red.vlaBoundL`, `Red.vmPtrCompound`, `Red.vmPtrIncDec`).
#guard has "slice.vla" "int f(int n) { return (int)sizeof(int[n]) + 1; }"
#guard has "slice.vla" "int f(int n, int (*p)[n]) { p += 1; return 0; }"
#guard has "slice.vla" "int f(int n, int (*p)[n]) { p -= 1; return 0; }"
#guard has "slice.vla" "int f(int n, int (*p)[n]) { ++p; return 0; }"
#guard has "slice.vla" "int f(int n, int (*p)[n]) { p--; return 0; }"
-- The decay of a VLA pointer from foreign code at an empty flexible array
-- member's as-if element, which the semantics leaves undefined where C17
-- 6.7.2.1p18 defines it (docs/C-SEMANTICS.md, *Lifting `slice.vla`*, case
-- 6): no dedicated refusal keeps it out, as the unit names no structure;
-- today `slice.vla` and the generic checks of variably modified types and
-- their conversions do, and this pins the whole set.
#guard ids? "void *row(void); int f(int n) { typedef int Row[n]; Row *p = row(); return *p != 0; }" ==
  some ["slice.vla", "slice.vla", "slice.vla", "slice.vla", "slice.conv", "slice.vla", "slice.vla"]
-- A reference through another name of a symbol that `__asm__` labels
-- share (`VarRef.global s (some n)`, lean-c-frontend a66caf2): refused
-- under `slice.asm-shared`, as an object and as a callee
-- (docs/C-SEMANTICS.md, *Names sharing a symbol*).
#guard has "slice.asm-shared" ("int x __asm__(\"s\") = 1; " ++ "ext" ++ "ern" ++
  " int y __asm__(\"s\"); int f(void) { return y; }")
#guard has "slice.asm-shared" ("int g(void) __asm__(\"t\"); int g(void) { return 1; } " ++
  "int h(void) __asm__(\"t\"); int f(void) { return h(); }")
-- Static initialisers through the other name, whose typed form the
-- rules do not resolve (#407): the startup check of a stuck invalid
-- initialiser, a GNU alias and an undefined weak symbol. Lifting the
-- refusal needs #407 first.
#guard has "slice.asm-shared" ("int x[2]; " ++ "ext" ++ "ern" ++ " int y[2] __asm__(\"x\"); int *p = (y + 3) - 2;")
#guard has "slice.asm-shared" ("int actual = 7; " ++ "ext" ++ "ern" ++ " int a __attribute__((alias(\"actual\"))); " ++
  "ext" ++ "ern" ++ " int y __asm__(\"a\"); int *p = &y;")
#guard has "slice.asm-shared" ("ext" ++ "ern" ++ " int w __asm__(\"slot\") __attribute__((weak)); " ++
  "ext" ++ "ern" ++ " int y __asm__(\"slot\") __attribute__((weak)); int *p = &y;")
-- An inline type name whose bound has a side effect, unsequenced with the
-- other operand (`vlaBoundExpr`, undefined, C17 6.5p2;
-- SemTestsVla `vla_bound_expr_unseq_ub`): refused, as every VLA construct.
#guard has "slice.vla" "int f(int i) { return sizeof(int[i++]) + i; }"
-- A `goto` out of a statement expression in a `return` inside a VLA's
-- scope, to a label still in it (C-SEMANTICS.md, Not covered, stuck):
-- refused.
#guard has "slice.vla" "int f(int n) { int a[n]; a[0] = 42; return ({ goto out; 0; }); out: return a[0]; }"
#guard has "slice.vla" "int f(int n) { int a[n]; a[0] = 42; for (;;) { return ({ break; 0; }); } return a[0]; }"
-- A statement expression of `void` value that allocates a VLA (no result
-- temporary since lean-c-frontend#173): refused, for the array and the
-- statement expression.
#guard ids? "int f(int n) { int r = 0; ({ int a[n]; a[0] = 42; (void)(r = a[0]); }); return r; }" ==
  some ["slice.vla", "slice.expr"]
/-- A statement expression at statement position (`Stmt.voidStmtExpr?`)
with no objects and no value is admitted: as the whole expression
statement, under a conversion to `void`, or as glibc's `assert` makes it,
the comma after a `(void) sizeof` constant. Its statements are checked as
statements, another such statement expression among them. Each ends in a
statement that is not an expression statement (here a compound
statement), so the frontend gives it no value. -/
theorem stmt_expr_stmt_admitted : True := by
  run_tac do
    let r := ["int f(int x) { ({ { x++; } }); return x; }",
      "int f(int x) { (void)({ if (x) x = 1; }); return x; }",
      ("void abort(void); int f(int x) { ((void) sizeof ((x) ? 1 : 0), " ++ "__extension__ ({ if (x) ; else abort(); })); return x; }"),
      "int f(int x) { ({ while (x) { x--; } }); return x; }",
      "int f(int x) { ({ x++; { ({ { x++; } }); } }); return x; }",
      "int f(int x) { ({}); ({ do { ++x; } while (0); }); return x; }"].map ids?
    unless r.all (· == some []) do throwError m!"got {repr r}"
  trivial

/-- Its statements are checked as any (a value outside the slice in them
is refused); a label, a jump (a `break` of a loop inside it too), a
declaration in a block inside it, or a `switch` in them is
`slice.stmt-expr`; a statement expression with objects or a value, or not
at statement position, is the node `slice.expr` refuses. -/
theorem stmt_expr_stmt_refused : True := by
  run_tac do
    let r := [("int f(int x) { ({ { x = ({ 1; }); } }); return x; }", "slice.expr"),
      ("int f(int x) { ({ if (x) goto out; }); out: return x; }", "slice.stmt-expr"),
      ("int f(int x) { for (;;) { ({ { break; } }); } return x; }", "slice.stmt-expr"),
      ("int f(int x) { for (;;) { ({ { continue; } }); } return x; }", "slice.stmt-expr"),
      ("int f(int x) { for (;;) { ({ for (;;) break; }); } return x; }", "slice.stmt-expr"),
      ("int f(int x) { ({ if (x) return 1; }); return x; }", "slice.stmt-expr"),
      ("int f(int x) { ({ { int t = 1; x = t; } }); return x; }", "slice.stmt-expr"),
      ("int f(int x) { ({ switch (x) { default: ; } }); return x; }", "slice.stmt-expr"),
      ("int f(int x) { ({ l: { x++; } }); return x; }", "slice.stmt-expr"),
      -- Objects of its own, no value.
      ("int f(int x) { ({ int t = 1; { x = t; } }); return x; }", "slice.expr"),
      -- A value.
      ("int f(int x) { ({ 1; }); return x; }", "slice.expr"),
      ("int f(int x) { ({ (void)({ { x++; } }); }); return x; }", "slice.expr"),
      -- Another comma left operand, or one with a side effect.
      ("int f(int x) { ((void)0, ({ { x++; } })); return x; }", "slice.expr"),
      ("int f(int x) { ((void)x++, ({ if (1) x++; })); return x; }", "slice.expr"),
      -- Not at statement position.
      ("int f(int x) { int y = ({ x++; x; }); return y; }", "slice.expr"),
      ("int f(int x) { return ({ { x++; } }), x; }", "slice.expr"),
      -- A forbidden statement inside a statement expression inside one.
      ("void f(void) { ({ for (;;) { ({ { break; } }); } }); }", "slice.stmt-expr")]
    for (src, id) in r do
      unless ids? src == some [id] do throwError m!"{src}: got {repr (ids? src)}"
    -- An `asm` statement among them: refused for the statement expression
    -- (whose message names it) and for itself.
    let src := "void f(void) { ({ __asm__(\"\"); }); }"
    unless ids? src == some ["slice.stmt-expr", "slice.asm"] do throwError m!"{src}: got {repr (ids? src)}"
    -- A block with an object and no initialiser (`seStmtOk`'s `xs.isEmpty`),
    -- a variably modified typedef (`vmDecl`), and a pragma: refused for the
    -- statement expression, and the last two also for themselves.
    let r2 := [("int f(int x) { ({ { int t; t = x; x = t; } }); return x; }", ["slice.stmt-expr"]),
      ("int f(int x) { ({ x++; { typedef int T[x]; } }); return x; }", ["slice.stmt-expr", "slice.vla"]),
      ("int f(int x) { ({\n#pragma GCC diagnostic push\n  { x++; } }); return x; }", ["slice.stmt-expr", "slice.pragma"])]
    for (src, ids) in r2 do
      unless ids? src == some ids do throwError m!"{src}: got {repr (ids? src)}"
    let ms := (elab? src).map fun p => (check p).toList.map (·.message)
    unless ms.map (fun ms => ms.any fun m => (m.splitOn "an asm statement").length > 1) == some true do
      throwError m!"{src}: got {repr ms}"
  trivial

-- A `goto` out of a statement expression in an `asm` operand, from a VLA's
-- scope (wrapped in its `vlaExit` since lean-c-frontend#197): refused, as an
-- `asm` statement.
#guard has "slice.asm" "void f(int n) { { int a[n]; asm volatile(\"\" : : \"r\" (({ goto out; 0; }))); } out: ; }"
-- An update of a `volatile` pointer to a VLA, one volatile read-modify-write
-- (`vmPtrIncDec`, `VolRMW.vmPtrIncDec`): refused, as a volatile pointer
-- object (`Slice.volObjTy`).
#guard has "slice.volatile" "int f(int n, volatile int *t) { int a[4][n]; int (*volatile p)[n] = a; (void)((p++, 0) + *t); return 0; }"
-- At `p`'s own declaration (line 3), not only at the VLA, `t` or the
-- initializer (line 4).
#guard (elab? "int f(int n, volatile int *t) {\n  int a[4][n];\n  int (*volatile p)[n] =\n    a;\n  (void)((p++, 0) + *t); return 0; }").map
  (fun p => ((check p).toList.filter (·.id == "slice.volatile")).any (·.loc.map (·.line) == some 3)) == some true
-- (pointer arithmetic on a pointer to one: `vla_nodes_rejected` below,
-- since the declaration of the pointer is refused already.)
-- Complex constants, `__real__` and `__builtin_complex`.
#guard has "slice.complex" "int f(void) { return (int)__real__ 1.0i; }"
#guard has "slice.complex" "int f(void) { return __builtin_complex(1.0, 2.0) != 0; }"
-- Atomic operations, also without an atomic object.
#guard ids? "int f(void) { __atomic_thread_fence(5); return 0; }" == some ["slice.atomic"]
#guard has "slice.atomic" "_Atomic int g; int f(void) { return g; }"
-- GCC's buffer form on `_Bool`, which the pinned frontend elaborates to a
-- buffer node with no rule (docs/C-SEMANTICS.md, *Known imprecisions*): refused.
#guard has "slice.atomic" "_Bool x; int f(void) { _Bool out; __atomic_load(&x, &out, 0); return out; }"
-- A load whose order is known only at run time: the frontend lowers it to
-- a call of the generic `__atomic_load` that it flags as generated
-- (`ExprNode.call`'s `generated`, lean-c-frontend#228, one helper site),
-- the only node of the body outside the slice; the slice refuses the
-- flagged call itself (`ExprNode.forbidden?`). The source string is a copy
-- of tests/intake/reject/atomic-generated-call.c's code, kept in step by
-- hand; the driver's profile refuses that file before the slice check.
#guard (elab? "int x; int f(int o) { return __atomic_load_n(&x, o); }").map (·.helperSites.size) == some 1
#guard ((elab? "int x; int f(int o) { return __atomic_load_n(&x, o); }").map fun p => (check p).toList.map
  (fun r => (r.id, r.message))) == some [("slice.atomic",
    "a call of a libatomic helper that the lowering of an atomic operation generates is outside the slice")]
-- The flag alone decides: the frontend's own generated call of the generic
-- `__atomic_load` (the first operand of the `return`'s comma), with its
-- flag cleared, is not refused (a handwritten call of the helper is an
-- ordinary call); with the flag kept, it is.
private def genCallNode? : Option ExprNode :=
  (elab? "int x; int f(int o) { return __atomic_load_n(&x, o); }").bind fun p =>
    (p.functions[0]?.bind (·.body)).bind fun b => match b.body with
      | .block _ ss => match (ss[0]? : Option Stmt) with
        | some (.ret (some (.mk (.comma c _) ..))) => some c.node
        | _ => none
      | _ => none
private def withGen : ExprNode → Bool → ExprNode
  | .call f a t _, g => .call f a t g
  | n, _ => n
#guard genCallNode?.map (fun n => match n with
  | .call (.mk (.conv .functionDecay (.mk (.var (.global "__atomic_load" none)) ..) ..) ..) _ _ true => true
  | _ => false) == some true
-- The other generic helpers the lowering calls (the buffer forms, with a
-- run-time order): each is one generated call, refused exactly so.
#guard ["int x, v; void f(int o) { __atomic_store(&x, &v, o); }",
    "int x, v, r; void f(int o) { __atomic_exchange(&x, &v, &r, o); }",
    "int x, v, r; void f(int o) { __atomic_compare_exchange(&x, &r, &v, 0, o, o); }"].all fun src =>
  (elab? src).map (fun p => (p.helperSites.size, (check p).toList.map (fun r => (r.id, r.message)))) ==
    some (1, [("slice.atomic",
      "a call of a libatomic helper that the lowering of an atomic operation generates is outside the slice")])
#guard genCallNode?.map (fun n => ExprNode.forbidden? (withGen n false)) == some none
#guard genCallNode?.map (fun n => (ExprNode.forbidden? (withGen n true)).map (·.1)) == some (some "slice.atomic")
-- A statement expression around the value form, whose write before it the
-- semantics does not settle as a call would (decision 72; *Known
-- imprecisions*, tests/intake/reject/atomic-stmtexpr-value.c): refused for
-- the statement expression, which intake does not look inside.
#guard ids? "int x; int f(void) { int i = 0; i += (i = 1, ({ __atomic_load_n(&x, 5); })); return i; }" == some ["slice.expr"]
-- A parameter of atomic structure type, which no rule binds (spurious
-- undefined behaviour in the semantics, docs/C-SEMANTICS.md, *Known
-- imprecisions*): refused in a definition and in a called external
-- declaration (its storage-class keyword spelled in pieces for the audit).
#guard ids? "struct S { int a; }; int g(_Atomic(struct S) arg) { return 0; }" == some ["slice.type", "slice.type", "slice.abi"]
#guard has "slice.type" ("struct S { int a; }; " ++ "ext" ++ "ern" ++
  " int g(_Atomic(struct S) arg); int f(void) { _Atomic(struct S) s; return g(s); }")
-- And a result of atomic structure type (`Step.retOutUB`, same entry).
#guard has "slice.type" "struct S { int a; }; _Atomic(struct S) g(void) { struct S s = {1}; return s; }"
-- Each by the signature check itself (its message names the role): a
-- called declaration (its call needs an atomic argument, refused too), and
-- a definition with no rejected expression in its body.
#guard (sigAt? ("struct S { int a; };\n" ++ "ext" ++ "ern" ++
    " int g(_Atomic(struct S) arg);\nint f(void) { _Atomic(struct S) s; return g(s); }")).map
  (·.any fun (m, l) => m.startsWith "a parameter of 'g'" && l == 2) == some true
#guard (sig? "struct S { int a; }; _Atomic(struct S) g(void) { for (;;) ; }").map
  (·.any (·.startsWith "the result of 'g'")) == some true
-- A lock-free query the frontend folds to a constant leaves no atomic
-- node, so `check` alone accepts it, its side effect kept as
-- `((void)p, 1)` (kim-em/lean-c-frontend#147, fixed in 83f9764); the
-- driver's profile (`frontendProfile`, without atomics) records an error
-- for the builtin during elaboration, and the driver rejects that result.
#guard ids? "int x, side; int f(void) { return __atomic_is_lock_free(4, (++side, &x)); }" == some []
-- `asm`: a statement, at file scope, and an explicit register variable.
#guard ids? "int f(void) { __asm__(\"nop\"); return 0; }" == some ["slice.asm"]
#guard ids? "__asm__(\".globl x\"); int f(void) { return 0; }" == some ["slice.asm"]
#guard ids? "int f(void) { register int r __asm__(\"rbx\") = 1; return r; }" == some ["slice.asm"]
-- A `#pragma` in a function body; one at file scope has no effect on the
-- unit's code.
#guard ids? "int f(void) {\n#pragma GCC diagnostic push\n  return 0; }" == some ["slice.pragma"]
#guard ids? "#pragma GCC diagnostic push\nint f(void) { return 0; }" == some []
-- `#pragma STDC FENV_ACCESS ON`: a floating operation in its scope, refused
-- by itself (without floats, where the pragma adds no refusal) and with the
-- pragma's file-scope refusal (`check`); the pragma alone, over integer
-- code, is accepted without floats and, with them, refused at file scope
-- (`fenvPragmas`).
#guard (idsAt? false "#pragma STDC FENV_ACCESS ON\nint f(double x) { return x > 1.0; }").map
  (·.contains "slice.fenv") == some true
#guard ids? "#pragma STDC FENV_ACCESS ON\nint f(double x) { return x > 1.0; }" == some ["slice.fenv", "slice.fenv"]
#guard idsAt? false "#pragma STDC FENV_ACCESS ON\nint f(int x) { return x + 1; }" == some []
#guard ids? "#pragma STDC FENV_ACCESS ON\nint f(int x) { return x + 1; }" == some ["slice.fenv"]
-- A builtin the frontend declares but does not fold.
#guard ids? "int f(void) { return __builtin_object_size(0, 0); }" == some ["slice.builtin"]
-- A cast of a pointer to its own type (an identity `cast`, #808), also
-- through a typedef name, of a pointer to a structure, a union, `void`,
-- a `const` pointee, a fixed-length row, a pointer, and at the floats
-- flag `float` and `double`, and of a null and a one-past pointer; a cast
-- to a different pointer type is a `pointerToPointer`.
#guard ids? "int f(int *p) { return *(int *)p; }" == some []
#guard ids? "union u { int a; char c; }; int f(union u *p) { return ((union u *)p)->a; }" == some []
#guard ids? "void *f(void *p) { return (void *)p; }" == some []
#guard ids? "int f(const int *p) { return *(const int *)p; }" == some []
#guard ids? "int f(int (*p)[3]) { return (*(int (*)[3])p)[1]; }" == some []
#guard idsAt? true "float f(float *p) { return *(float *)p; }" == some []
#guard idsAt? true "double f(double *p) { return *(double *)p; }" == some []
#guard ids? "int f(void) { int a[2]; int *p = 0; int *e = a + 2; return (int *)p == 0 && (int *)e != a; }" == some []
-- An identity cast hides no refused conversion under it: mixed-arm
-- representation access, a type-punned character store written inline,
-- and a back-cast to a structure stay refused (the read is in place, in
-- since the `slice.pun` read lift).
#guard ids? "int f(int *p, int k) { int x = 0; return *(int *)(int *)(void *)(k ? &x : p); }" == some ["slice.expr"]
#guard ids? "struct T { int i; } y; int f(void) { return *(char *)(char *)&y.i; }" == some []
#guard ids? "struct T { int i; } y; void f(void) { *(char *)(char *)&y.i = 1; }" == some ["slice.pun"]
-- (A byte view of an integer variable is in since #361 P1, through an
-- identity cast too, `Slice.varView`.)
#guard ids? "int f(void) { int x = 1; return *(char *)(char *)&x; }" == some []
#guard ids? "int f(int k) { char c = 0; int x = 0; return *(char *)(char *)(k ? &c : (char *)&x); }" == some ["slice.expr"]
#guard ids? "struct S { int a; }; struct S *g; void f(void) { int x = 0; g = (struct S *)(int *)&x; }" == some []
#guard ids? "typedef unsigned char byte; int f(byte *p, int u) { return ((byte *)p)[u]; }" == some []
#guard ids? "struct s { int a; }; int f(struct s *p) { return ((struct s *)p)->a; }" == some []
#guard ids? "int f(int **p) { return **(int **)p; }" == some []
-- Conversions between object pointers and integer types, both ways, are
-- in the slice since #440 PR 3b (C17 6.3.2.3p5, p6): to and from every
-- integer type of the slice, signed or not, and `void *`; in a static
-- initializer an integer-to-pointer one (a retained pointer-to-integer one
-- is refused, below).
#guard ids? "long f(int *p) { return (long)p; }" == some []
#guard ids? "unsigned char f(int *p) { return (unsigned char)p; }" == some []
#guard ids? "int *f(unsigned long n) { return (int *)n; }" == some []
#guard ids? "int *f(short n) { return (int *)n; }" == some []
#guard ids? "struct S { int x; }; struct S *f(unsigned long n) { return (struct S *)n; }" == some []
#guard ids? "int *p = (int *)16;" == some []
#guard ids? "int *f(void) { _Bool b = 1; return (int *)b; }" == some []
-- A pointer-to-integer conversion the frontend retains in a static
-- initializer (C17 6.6p10, an extension GCC takes) is refused, also
-- inside an aggregate and of a null pointer, conservatively: the
-- semantics' startup memory does not keep the exposure it makes
-- (`Slice.checkStaticInit`). Not where the value is already refused, and
-- not a numeric value the frontend folds to a constant; an
-- integer-to-pointer conversion is admitted (`int *p = (int *)16;` above).
#guard ids? "int x; struct S { unsigned long n; } s = { (unsigned long)&x };" == some ["slice.init"]
#guard ids? "long t = (long)(int *)0;" == some ["slice.init"]
#guard ids? "int x; unsigned long a[1] = { (unsigned long)&x };" == some ["slice.init"]
#guard ids? "int x; union U { unsigned long n; } u = { (unsigned long)&x };" == some ["slice.init"]
#guard ids? "static int x; static struct S { unsigned long n; } s = { (unsigned long)&x };" == some ["slice.init"]
#guard ids? "int x; int a[3] = { [1] = 4, [0] = 3, [2] = 1 }; int f(void) { int b[3] = { [1] = 4, [0] = 3, [2] = ((long)&x != 0) }; return b[0]; }" == some ["slice.init-order"]
#guard ids? "void g(void); long t = (long)&g;" == some ["slice.conv"]
#guard ids? "unsigned char n = (unsigned char)(void *)256;" == some []
-- Where a conversion between a pointer and an integer is evaluated
-- matters (exposure), so it is not pure (`Expr.readsNothing`): in the
-- retained values of an automatic initialiser's steps, one out of layout
-- order with one, a GNU range replicating one, and an integer-to-pointer
-- one with another value that may read or have a side effect, in layout
-- order too, are refused (`intToPtrSiblingAt?`: in the sibling guards
-- further down, the second of which is Codex round 7's witness,
-- evaluating the second value first exposes `b` before the first is
-- converted); with pure siblings the sibling guard admits one in layout
-- order (the self-reference rule still refuses one naming the object
-- beside a zero step), and so is one an override drops.
#guard ids? "static int a[1] = {3}, b[1] = {7}; int f(void) { int *p = a + 1, *q = b; if (p != q) return 0; int *v[2] = { [1] = (int *)((unsigned long)a + sizeof a), [0] = (int *)(unsigned long)b }; return *v[1]; }" == some ["slice.init-order"]
#guard ids? "int a[3]; int f(void) { int *v[2] = { [0 ... 1] = (int *)((unsigned long)a + sizeof a) }; return v[0] == v[1]; }" == some ["slice.range"]
-- Each direction alone, in an automatic object's initialiser; a static
-- one is checked as its values.
#guard ids? "int x; int f(void) { unsigned long v[2] = { [1] = (unsigned long)&x, [0] = 1 }; return v[0] == 1; }" == some ["slice.init-order"]
#guard ids? "int f(void) { int *v[2] = { [1] = (int *)16, [0] = 0 }; return v[0] == 0; }" == some ["slice.init-order"]
#guard ids? "int x; int f(void) { unsigned long v[2] = { [0 ... 1] = (unsigned long)&x }; return v[0] == v[1]; }" == some ["slice.range"]
#guard ids? "int f(void) { int *v[2] = { [0 ... 1] = (int *)16 }; return v[0] == v[1]; }" == some ["slice.range"]
-- Its null pointer constant and `_Bool` neighbours are accepted
-- (`.nullToPointer`, `.toBool`: not excluded by `Expr.readsNothing`).
#guard ids? "int f(void) { int *v[2] = { [0 ... 1] = 0 }; return v[0] == v[1]; }" == some []
#guard ids? "int f(void) { int *v[2] = { [0 ... 1] = (int *)0 }; return v[0] == v[1]; }" == some []
#guard ids? "int f(void) { int x; int v[2] = { [0 ... 1] = (_Bool)&x }; return v[0]; }" == some []
-- Two leaves of one braced range at their own offsets: each cast is
-- replicated (`checkReplicated`) and the other one's sibling
-- (`intToPtrSiblingAt?`).
#guard ids? "int f(void) { struct S { int *p, *q; } a[2] = { [0 ... 1] = {(int *)16, (int *)32} }; return 0; }" ==
  some ["slice.range", "slice.init-order"]
#guard ids? "int *p[2] = { [0 ... 1] = (int *)16 };" == some []
#guard ids? "int *p[2] = { [1] = (int *)16, [0] = 0 };" == some []
#guard ids? "int a[3]; int f(unsigned long n) { int *v[2] = { (int *)n, (int *)((unsigned long)a + sizeof a) }; return v[0] == v[1]; }" == some ["slice.init-order"]
#guard ids? "static int a[2] = {3, 4}, b[2] = {7, 9}; int f(void) { int *end = a + 2, *start = b; if (end != start) return 0; int *v[2] = { (int *)((unsigned long)a + 3 * sizeof(int)), (int *)(unsigned long)b }; return *v[0]; }" == some ["slice.init-order"]
#guard ids? "int *g(void); int f(unsigned long n) { int *v[2] = { (int *)n, g() }; return v[0] == v[1]; }" == some ["slice.init-order"]
#guard ids? "int f(unsigned long n, int *p) { int *v[2] = { (int *)n, p }; return v[0] == v[1]; }" == some ["slice.init-order"]
#guard ids? "int f(unsigned long n) { int *v[3] = { (int *)n, 0, (int *)0 }; return v[0] == v[1]; }" == some []
#guard ids? "int f(unsigned long n) { int *v[2] = { [0] = (int *)n, [1] = 0 }; return !v[1]; }" == some []
#guard ids? "int f(unsigned long n) { int *v[2] = { [1] = (int *)n, [1] = 0, [0] = 0 }; return !v[0]; }" == some []
-- Byte element-access spellings outside `goodPun`'s forms are admitted
-- only as reads in place (since the `slice.pun` read lift): a conditional. Since
-- #361 P1 any pointer arithmetic and `&*` in the chain are among its
-- forms (`Slice.punBase`), and an access wider than a byte is admitted
-- in any form (`Slice.wideChunk`).
#guard ids? "unsigned char f(int k, unsigned char *p, unsigned long n) { return *(k ? p : (unsigned char *)n); }" == some []
#guard ids? "void f(int k, unsigned char *p, unsigned long n) { *(k ? p : (unsigned char *)n) = 1; }" == some ["slice.pun"]
#guard ids? "unsigned char f(unsigned long n) { return *((unsigned char *)n + 1 + 1); }" == some []
#guard ids? "unsigned char f(unsigned long n) { return *&*(unsigned char *)n; }" == some []
#guard ids? "int f(unsigned long n) { return *((int *)n + 1 + 1); }" == some []
#guard ids? "int f(int k, int *p, unsigned long n) { return *(k ? p : (int *)n); }" == some []
#guard ids? "int f(unsigned long n) { return *&*(int *)n; }" == some []
-- The integer spellings of the recorded byte-value gaps are admitted
-- (docs/C-SEMANTICS.md, `c17-143`, `c17-144`, `c17-147`).
#guard ids? "unsigned char f(void) { int x = 1; int *p = &x; unsigned char c; __builtin_memcpy(&c, (unsigned char *)(unsigned long)&p, 1); return c; }" == some []
#guard ids? "unsigned char f(void) { int *p; { int x = 1; p = &x; } return ((unsigned char *)(unsigned long)&p)[0]; }" == some []
#guard ids? "unsigned f(void) { unsigned x; unsigned *q = &x; (void)q; return *(unsigned *)(unsigned long)&x + 1u; }" == some []
-- `punBase` through a pointer conversion of equal alignment.
#guard ids? "unsigned f(unsigned long n) { return *(unsigned *)(int *)n; }" == some []
-- One outer pointer offset either way (C17 6.5.6p8).
#guard ids? "int f(unsigned long n) { return *((int *)n - 1); }" == some []
#guard ids? "static int x = 7; static unsigned long t = (unsigned long)&x; int f(void) { return t != 0; }" == some ["slice.init"]
#guard ids? "int f(void) { static int x = 7; static unsigned long t = (unsigned long)&x; return t != 0; }" == some ["slice.init"]
-- A slice-level control (through lean-cc the frontend's `x.0` name of a
-- block-scope static is refused, `names.symbol`); the file-scope form:
#guard ids? "int f(void) { static int x = 7; unsigned long t = (unsigned long)&x; return t != 0; }" == some []
#guard ids? "static int x = 7; int f(void) { unsigned long t = (unsigned long)&x; return t != 0; }" == some []
-- A conversion to a structure pointer of a conversion from an integer
-- is in since P2 of #361 (`checkBackCast` removed): no access follows it.
#guard ids? "struct S { int a; }; struct S *f(unsigned long n) { return (struct S *)(int *)n; }" == some []
-- A conversion to `_Bool` stays `toBool`'s, and function pointers stay
-- out, both ways (`slice.conv`, fn-ptr F5; the parameter and the result
-- are in the slice since fn-ptr F3b-i).
#guard ids? "_Bool f(int *p) { return (_Bool)p; }" == some []
#guard ids? "void g(void); long f(void) { return (long)g; }" == some ["slice.conv"]
#guard ids? "long f(void (*fp)(void)) { return (long)fp; }" == some ["slice.conv"]
#guard ids? "typedef void F(void); F *f(long n) { return (F *)n; }" == some ["slice.conv"]
-- A member access through an inline integer-to-pointer conversion is
-- refused (`slice.pun`, `Slice.tcIn`), as one through a type-changing
-- pointer conversion is: the semantics classifies it as a possible
-- representation access (`C.ptrCast`), unlike one through a pointer
-- loaded from a variable, so a one-byte member store through it would
-- conflict with an unsequenced store to the overlapping bytes of another
-- union member reached through another structure pointer, where C17
-- 6.5p2 does not make the expression undefined. The conditional form is
-- refused too (since the `slice.pun` read lift a store also by `slice.pun-unseq`,
-- with the unsequenced store; a read in place is admitted, and the
-- `&` of one stays refused); an element access through the conversion is admitted
-- (`C.elemRepr` classifies it as `*p`), and so is the same expression
-- through the pointer variables (#440 PR 3b).
#guard ids? "struct A { unsigned char c; }; struct B { unsigned i; }; union U { struct A a; struct B b; }; static union U u; int f(void) { void *v = &u; struct A *p = v; struct B *q = v; unsigned long n = (unsigned long)p; return (((struct A *)n)->c = 1) + (q->i = 2); }" == some ["slice.pun", "slice.pun-unseq"]
#guard ids? "struct A { unsigned char c; }; struct B { unsigned i; }; union U { struct A a; struct B b; }; static union U u; int f(int k) { void *v = &u; struct A *p = v; struct B *q = v; unsigned long n = (unsigned long)p; return ((k ? p : (struct A *)n)->c = 1) + (q->i = 2); }" == some ["slice.pun", "slice.pun", "slice.pun-unseq"]
#guard ids? "struct A { unsigned char c; }; struct B { unsigned i; }; union U { struct A a; struct B b; }; static union U u; int f(void) { void *v = &u; struct A *p = v; struct B *q = v; return (p->c = 1) + (q->i = 2); }" == some []
#guard ids? "struct S { unsigned char a; } s; unsigned char f(unsigned long n) { return ((struct S *)n)->a; }" == some []
#guard ids? "struct S { unsigned char a; } s; void f(unsigned long n) { ((struct S *)n)->a = 1; }" == some ["slice.pun"]
#guard ids? "struct S { unsigned char a; } s; unsigned char f(unsigned long n) { return (&((struct S *)n)->a)[0]; }" == some ["slice.pun"]
-- An access wider than a byte is admitted (`Slice.wideChunk`, #361 P1).
#guard ids? "struct S { int a; } s; int f(unsigned long n) { return ((struct S *)n)->a; }" == some []
#guard ids? "struct S { int a; } s; int f(unsigned long n) { return (&((struct S *)n)->a)[0]; }" == some []
-- Not only integer chunks: a pointer and a `double` member.
#guard ids? "struct S { int a; int *p; } s; int f(void *v) { return ((struct S *)v)->p != 0; }" == some []
#guard ids? "struct S { int a; double d; } s; double f(void *v) { return ((struct S *)v)->d; }" == some []
#guard ids? "struct A { unsigned char c; }; struct B { unsigned i; }; union U { struct A a; struct B b; }; static union U u; int f(void) { void *v = &u; struct B *q = v; unsigned long n = (unsigned long)v; return (*&((struct A *)n)->c = 1) + (q->i = 2); }" == some ["slice.pun", "slice.pun", "slice.pun-unseq"]
#guard ids? "int f(unsigned long n) { return *(int *)n + ((unsigned char *)n)[1] + *((int *)n + 1); }" == some []
-- Where the conditional's arms are classified differently and a
-- qualifier conversion is above them, the refusal is `slice.expr`'s
-- (`mixedConv`, checked first).
#guard ids? "struct S { int a; } s; int f(int k, unsigned long n) { return ((const struct S *)(k ? &s : (struct S *)n))->a; }" == some ["slice.expr", "slice.expr"]
-- An element access through the conversion to a declared member of
-- another union member's structure, against an unsequenced store to an
-- overlapping member reached through another structure pointer, is
-- admitted, as the same access through a pointer held in a variable is:
-- the recorded gap of a member reached through a converted pointer
-- (#455; docs/C-SEMANTICS.md, *A byte member reached through a pointer*,
-- *Union members of the same size at the same offset*).
#guard ids? "struct A { unsigned char c; }; struct B { unsigned i; }; static union U { struct A a; struct B b; } u; int f(void) { void *v = &u; struct A *p = v; struct B *q = v; unsigned long n = (unsigned long)&p->c; return (*(unsigned char *)n = 1) + (q->i = 2); }" == some []
#guard ids? "struct A { unsigned char c; }; struct B { unsigned i; }; static union U { struct A a; struct B b; } u; int f(void) { void *v = &u; struct A *p = v; struct B *q = v; unsigned char *r = &p->c; return (*r = 1) + (q->i = 2); }" == some []
#guard ids? "struct A { long x; }; struct B { long long y; }; static union U { struct A a; struct B b; } u; int f(void) { void *v = &u; struct A *p = v; struct B *q = v; unsigned long n = (unsigned long)&p->x; return (*(long *)n = 1) + (q->y = 2); }" == some []
#guard ids? "union U { int i; unsigned u; } g; int f(void) { return ((union U *)(unsigned long)&g)->i + (g.u = 1); }" == some ["slice.union-unseq"]
-- A member reached through a converted pointer to the union (6.7.2.1p16)
-- beside a store to another member of a type 6.5p7 does not let it
-- alias, with no character access: the recorded gap (#455;
-- docs/C-SEMANTICS.md, *Union members of the same size at the same
-- offset*), inline (through an integer, 6.3.2.3p5 and p6) and through a
-- variable.
#guard ids? "union U { long l; long long ll; } g; long f(void) { return *(long *)(unsigned long)&g + (g.ll = 1); }" == some []
#guard ids? "union U { long l; long long ll; } g; long f(void) { long *p = (long *)&g; return *p + (g.ll = 1); }" == some []
-- The same pointer obtained by reinterpreting the representation of a
-- pointer to the union through another union's member (6.5.2.3p3): the
-- same gap (#455, ruling on #1086 round 1).
#guard ids? "union U { long l; long long ll; } g; union P { union U *pu; long *pl; } x; long f(void) { x.pu = &g; long *p = x.pl; return *p + (g.ll = 1); }" == some []
#guard ids? "struct S { int a; int b; } s; int f(void) { return ((struct S *)(unsigned long)&s)->a + (s.b = 1); }" == some []
-- A byte read in place beside an unsequenced store to a declared scalar
-- (`FullFacts.riskyWrite` false) is in (the `slice.pun` read lift).
#guard ids? "struct S { unsigned char a; int b; } s; int f(void) { return ((struct S *)(unsigned long)&s)->a + (s.b = 1); }" == some []
-- docs/C-SEMANTICS.md `c17-144` (ledger 104 a): a read wider than a byte
-- of a pointer object after its pointee dies is admitted written inline
-- (#361 P1, `Slice.wideChunk`) as through an `unsigned *` held in a
-- variable (the same touch and value); the inline byte read is in since
-- the `slice.pun` read lift (a read in place), the inline byte store stays refused.
#guard ids? "static int *p; unsigned f(void) { { int x; p = &x; } return *(unsigned *)(void *)&p; }" == some []
#guard ids? "static int *p; unsigned f(void) { unsigned *q = (unsigned *)(void *)&p; { int x; p = &x; } return *q; }" == some []
#guard ids? "static int *p; int f(void) { { int x; p = &x; } return ((unsigned char *)&p)[0] != 0; }" == some []
#guard ids? "static int *p; void f(void) { ((unsigned char *)&p)[0] = 0; }" == some ["slice.pun"]
-- A bit-field in a one-byte storage unit through a type-changing cast
-- stays refused: bit-fields are outside the slice (`ExprNode.forbidden?`),
-- and `bfTouch` never reads the representation classification.
#guard ids? "struct B { unsigned char b : 1; }; int f(unsigned long n) { return ((struct B *)n)->b; }" == some ["slice.expr"]
#guard ids? "struct B { unsigned b : 1; }; int f(unsigned long n) { return ((struct B *)n)->b; }" == some ["slice.expr"]
-- A one-byte member of a visible union against an overlapping store, and
-- a disjoint byte-member control (the byte is a declared member, not a
-- representation access, 6.2.5p20).
#guard ids? "union U { unsigned char c; unsigned i; } g; int f(void) { return (g.c = 1) + (g.i = 2); }" == some ["slice.union-unseq"]
#guard ids? "struct S { unsigned char c; unsigned i; } g; int f(void) { return (g.c = 1) + (g.i = 2); }" == some []
/-- The two conversion predicates of #440 PR 3b at their edges: a
pointer-to-integer conversion to `_Bool` is not one (`toBool` is), an
integer-to-pointer conversion needs an integer operand, and each admits
its ordinary case. -/
theorem conv_ptr_int_edges :
    ptrToIntConv #[] (.mk (.pointer (.mk (.int .int) {} none)) {} none) (.mk (.int .bool) {} none) = false ∧
      intToPtrConv #[] (.mk (.pointer (.mk (.int .int) {} none)) {} none) (.mk (.pointer (.mk (.int .int) {} none)) {} none) = false ∧
      ptrToIntConv #[] (.mk (.pointer (.mk (.int .int) {} none)) {} none) (.mk (.int .long) {} none) = true ∧
      intToPtrConv #[] (.mk (.int .long) {} none) (.mk (.pointer (.mk (.int .int) {} none)) {} none) = true := by
  decide
-- An aligned typedef (`Quals.align`).
#guard onlyType "typedef int a16 __attribute__((aligned(16))); a16 g; int f(void) { return g; }"
-- A common symbol is admitted, a const common definition refused; and
-- a thread-local object.
#guard ids? "int g __attribute__((common)); int f(void) { return g; }" == some []
#guard ids? "const int g __attribute__((common)); int f(void) { return g; }" == some ["slice.const-common"]
#guard ids? "const int g __attribute__((common)) = 1; int f(void) { return g; }" == some []
-- The qualifier boundary (`C.constObj`): an array of `const` elements and
-- a `const` pointer are `const` objects; a pointer to `const` is not.
#guard ids? "const int g[2] __attribute__((common)); int f(void) { return g[0]; }" == some ["slice.const-common"]
#guard ids? "int * const g __attribute__((common)); int f(void) { return g != 0; }" == some ["slice.const-common"]
#guard ids? "const int *g __attribute__((common)); int f(void) { return g != 0; }" == some []
#guard ids? "_Thread_local int g; int f(void) { return g; }" == some ["slice.global"]
-- An initialiser whose folding has a floating result C does not fix
-- (`GlobalInit.freeFloat`); one whose results are fixed is accepted.
#guard ids? "int g = 0.0 / 0.0 != 0; int f(void) { return g; }" == some ["slice.init"]
#guard ids? "int g = 0.5 + 0.25 > 0; int f(void) { return g; }" == some []

/-! Kernel-checked forms of some of these refusals, the regression tests
of their mutation checks. -/

private def ulQ : QualType := .mk (.int .ulong) {} none
private def ex (n : ExprNode) (q : QualType) : Expr := .mk n q .rvalue (at_ "t.c")

/-- `p`, an lvalue of type `int (*)[n]`, a pointer to a variable length array. -/
private def vlaPtrLv : Expr :=
  .mk (.var (.local "p")) (.mk (.pointer (.mk (.array (.mk (.int .int) {} none) (.variable "__vla_bound.0")) {} none)) {} none)
    .lvalue (at_ "t.c")

/-- The frontend's three VLA nodes are refused by their own rule
(`slice.vla`), not only by their operands' types; the updates on a
modifiable pointer-to-VLA lvalue, as the frontend builds them. The
decision-72 traversals (`Slice.ExprNode.facts`) count the updates' own
read and write (`vla_update_facts` below). -/
theorem vla_nodes_forbidden :
    ((ExprNode.forbidden? (.vlaBoundExpr "__vla_bound.0" (ex (.intConst 1) ulQ) (ex (.intConst 1) ulQ))).map (·.1),
      (ExprNode.forbidden? (.vmPtrCompoundAssign vlaPtrLv (ex (.intConst 1) ulQ)
        (ex (.intConst 1) ulQ) false)).map (·.1),
      (ExprNode.forbidden? (.vmPtrIncDec true true vlaPtrLv (ex (.intConst 1) ulQ))).map (·.1)) =
    (some "slice.vla", some "slice.vla", some "slice.vla") := by
  decide +kernel

/-- A reference through another name of a symbol `__asm__` labels share is
`slice.asm-shared`, as an object and as a callee; through the entry's own
name it is not forbidden. -/
theorem asm_shared_rejected :
    ((ExprNode.forbidden? (.var (.global "s" (some "y")))).map (·.1),
      (ExprNode.forbidden? (.var (.global "s" none))).map (·.1),
      idsOf (checkNode #[] (at_ "t.c") intQ false (.var (.global "s" (some "y")))).rejections,
      idsOf (checkCallee #[] (at_ "t.c") (.mk (.conv .functionDecay (.mk (.var (.global "t" (some "h"))) intQ .lvalue
        (at_ "t.c")) false false []) intQ .rvalue (at_ "t.c")) (.mk intQ [] false true) #[]).rejections) =
    (some "slice.asm-shared", none, ["slice.asm-shared"], ["slice.asm-shared"]) := by
  decide +kernel
private def ipQ : QualType := .mk (.pointer intQ) {} none
private def pLv : Expr := .mk (.var (.local "p")) ipQ .lvalue (at_ "t.c")
private def pV : Expr := ex (.conv .lvalue pLv false false []) ipQ
private def pVar : LocalVar := { name := "p", source := "p", type := ipQ, align := 8, loc := at_ "t.c" }
/-- `int f(void) { int *p; ss; return 0; }` -/
private def withP (ss : Array Stmt) : Program :=
  unit #[mkFn "f" "t.c" .external [] #[pVar] (.block #["p"] (ss.push (.ret (some i0))))]

theorem sizeof_alignof_accepted :
    idsOf (check (inBody #[.expr (ex (.sizeofType intQ 4 false) ulQ), .expr (ex (.alignofType intQ 4 false) ulQ)])) = [] := by
  decide +kernel

/-- A function declared with a qualified function type
(`FunctionDecl.typeQuals`, lean-c-frontend#384: `const FT f;`) is refused;
without the qualifiers the same function is accepted. -/
theorem function_type_quals_rejected :
    idsOf (check (unit #[{ mkFn "f" "t.c" .external [] #[] ret0 with typeQuals := { volatile := true } }])) = ["slice.function"] ∧
      idsOf (check (unit #[{ mkFn "f" "t.c" .external [] #[] ret0 with typeQuals := { const := true } }])) = ["slice.function"] ∧
      idsOf (check (unit #[mkFn "f" "t.c" .external [] #[] ret0])) = [] := by
  decide +kernel

/-- A `sizeof` or alignof whose operand had a size expression the
frontend dropped (`erasedVM`, lean-c-frontend#386) is refused. -/
theorem sizeof_alignof_erased_vm_rejected :
    idsOf (check (inBody #[.expr (ex (.sizeofType intQ 4 true) ulQ)])) = ["slice.vla"] ∧
      idsOf (check (inBody #[.expr (ex (.alignofType intQ 4 true) ulQ)])) = ["slice.vla"] := by
  decide +kernel

/-- `({})`: a statement expression with no objects, no statements, no
value and the type `void`. -/
private def seV : Expr := ex (.stmtExpr #[] #[] none) voidQ
/-- `(void)e`, its conversion marked `fenvAccess` or not. -/
private def toVoidF (e : Expr) (fe : Bool) : Expr := ex (.conv .toVoid e true fe []) voidQ
/-- glibc's assert shape `((void)l, ({}))`. -/
private def seComma (l : Expr) : Expr := ex (.comma (toVoidF l false) seV) voidQ

/-- The expression around a statement expression at statement position
(`checkSEShell`) is checked as any other: a conversion to `void` marked
`fenvAccess` is refused (`slice.fenv`), as the outer cast and as the
comma's left operand, and so is a left `sizeof` whose result type is
volatile (`slice.volatile`, the operand of `(void)` with a volatile part). A left `sizeof` whose operand had a size
expression the frontend dropped (`erasedVM`) is not in the view's comma
form, so the ordinary path refuses it (`slice.vla`) and the statement
expression (`slice.expr`). The unmarked forms are admitted. -/
theorem stmt_expr_stmt_shell_checked :
    idsOf (check (inBody #[.expr seV, .expr (toVoidF seV false), .expr (seComma (ex (.sizeofType intQ 4 false) ulQ))])) = [] ∧
      idsOf (check (inBody #[.expr (toVoidF seV true)])) = ["slice.fenv"] ∧
      idsOf (check (inBody #[.expr (ex (.comma (toVoidF (ex (.sizeofType intQ 4 false) ulQ) true) seV) voidQ)])) = ["slice.fenv"] ∧
      idsOf (check (inBody #[.expr (seComma (ex (.sizeofType intQ 4 false) (.mk (.int .ulong) { volatile := true } none)))])) = ["slice.volatile"] ∧
      idsOf (check (inBody #[.expr (seComma (ex (.sizeofType intQ 4 true) ulQ))])) = ["slice.vla", "slice.expr"] := by
  decide +kernel

/-- A node flagged `fenvAccess` (in the scope of `#pragma STDC FENV_ACCESS
ON`) is refused; the same node without the flag is accepted. -/
theorem fenv_rejected :
    (idsOf (check (inBody #[.expr (ex (.arith .add (.signed 32) i0 i0 true) intQ)])),
      idsOf (check (inBody #[.expr (ex (.arith .add (.signed 32) i0 i0 false) intQ)]))) =
      (["slice.fenv"], []) := by
  decide +kernel

/-- A cast of a pointer to its own type (the frontend's identity `cast`,
#808) is accepted, as is a `pointerToPointer` conversion between
identical types; another integer conversion kind between identical
pointer types (which the frontend never emits, `Scoped`'s note), and a
`cast` of a pointer to an integer type, are refused. -/
theorem identity_cast_accepted :
    (idsOf (check (withP #[.expr (ex (.conv .cast pV false false []) ipQ)])),
      idsOf (check (withP #[.expr (ex (.conv .pointerToPointer pV false false []) ipQ)])),
      idsOf (check (withP #[.expr (ex (.conv .assign pV false false []) ipQ)])),
      idsOf (check (withP #[.expr (ex (.conv .cast pV false false []) intQ)]))) =
      ([], [], ["slice.conv"], ["slice.conv"]) := by
  decide +kernel

private def cipQ : QualType := .mk (.pointer (.mk (.int .int) { const := true } none)) {} none
private def a2pQ : QualType := .mk (.pointer (.mk (.array intQ (.fixed 2)) {} none)) {} none
private def aupQ : QualType := .mk (.pointer (.mk (.array intQ .incomplete) {} none)) {} none

/-- `Slice.identityPtrCast` asks compatible types (`C.tyCompat`): `int *`
and `const int *` have one slice type but are not compatible (C17
6.7.3p10); and a result type in the slice: `int (*)[]` is compatible with
`int (*)[2]` (6.7.6.2p6) but outside the slice. -/
theorem identity_cast_compat :
    (identityPtrCast #[] .cast ipQ ipQ, identityPtrCast #[] .cast ipQ cipQ,
      identityPtrCast #[] .cast a2pQ a2pQ, identityPtrCast #[] .cast a2pQ aupQ) =
      (true, false, true, false) := by
  decide +kernel

/-- A `cast` of `_Bool` to `_Bool` is no identity pointer cast
(`Slice.identityPtrCast` asks a pointer): an integer conversion to
`_Bool` is refused (its conversion is `toBool`). -/
theorem identity_cast_int :
    idsOf (check (inBody #[.expr (ex (.conv .cast (ex (.intConst 0) boolQ) false false []) boolQ)])) =
      ["slice.conv"] := by
  decide +kernel

/-- An integer-to-pointer conversion is a type-changing conversion for
`slice.pun` (`tcIn`) and a base of an element access it admits
(`punBase`): `*(int *)n` is in (#440 PR 3b), and a byte member through
`(struct s *)n` is no recognised form (`.base` mode; the intake refuses it
only when it is not read in place, since the `slice.pun` read lift). -/
theorem intToPtr_pun :
    (tcIn #[] (ex (.conv .intToPointer i0 false false []) ipQ), punBase (ex (.conv .intToPointer i0 false false []) ipQ)) =
      (true, true) := by
  decide

private def ucQ : QualType := .mk (.int .uchar) {} none
private def ucpQ : QualType := .mk (.pointer ucQ) {} none
private def sQ : QualType := .mk (.composite 0) {} none
/-- `(unsigned char *)n`, a byte pointer converted from an integer. -/
private def ucN : Expr := ex (.conv .intToPointer i0 false false []) ucpQ
/-- `(unsigned char *)&v` for a variable `v` of type `q`. -/
private def ucView (q : QualType) : Expr :=
  ex (.conv .pointerToPointer (ex (.addrOf (.mk (.var (.local "x")) q .lvalue (at_ "t.c"))) (.mk (.pointer q) {} none))
    false false []) ucpQ

/-- #361 P1's recognised forms: `punBase` follows pointer arithmetic and
`&*` (`(unsigned char *)n + 1`, `&*(unsigned char *)n`); `varView` takes
the address of a variable of a scalar type, through a conversion and
pointer arithmetic, but not of a structure or a pointer (`c17-144`'s
inline byte read is no `varView`, and passes only as a read in place); `wideChunk` holds of an
access wider than a byte only, not of a byte or a structure. -/
theorem pun_p1_forms :
    punBase (ex (.ptrAdd ucN i0 1 false) ucpQ) = true ∧
      punBase (ex (.addrOf (ex (.deref ucN false) ucQ)) ucpQ) = true ∧
      varView #[] (ucView uQ) = true ∧ varView #[] (ex (.ptrAdd (ucView uQ) i0 1 false) ucpQ) = true ∧
      varView #[] (ucView sQ) = false ∧ varView #[] (ucView ucpQ) = false ∧
      wideChunk #[] uQ = true ∧ wideChunk #[] ucQ = false ∧ wideChunk #[] sQ = false := by
  decide

private def longQ : QualType := .mk (.int .long) {} none

/-- A pointer-to-integer conversion retained in a static initializer is
refused (`slice.init`), conservatively, here of a null pointer, which
exposes nothing (the guards above cover an address, whose exposure
startup memory does not keep). An integer-to-pointer one is admitted
(#440 PR 3b). -/
private def ptrToIntE : Expr :=
  ex (.conv .pointerToInt (ex (.conv .nullToPointer i0 false false []) ipQ) false false []) longQ
private def intToPtrE : Expr := ex (.conv .intToPointer i0 false false []) ipQ
/-- `ptrToIntE` at another position. -/
private def ptrToIntAt9 : Expr :=
  match ptrToIntE with | .mk n q k _ => .mk n q k { at_ "t.c" with offset := 9 }

/-- Neither conversion between a pointer and an integer is pure for the
initialiser checks (`Expr.readsNothing`): where it is evaluated matters
(#440 PR 3b). -/
theorem ptr_int_conv_impure :
    (Expr.readsNothing ptrToIntE, Expr.readsNothing intToPtrE, Expr.readsNothing i0) = (false, false, true) := by
  decide

/-- An integer-to-pointer conversion in one value of an initialiser and
a value that may read or have a side effect in another is refused, in
layout order too; with pure siblings, or alone, it is admitted. -/
theorem intToPtr_sibling :
    ((intToPtrSiblingAt? [.store #[] intToPtrE, .store #[] ptrToIntAt9]).isSome,
      (intToPtrSiblingAt? [.store #[] intToPtrE, .store #[] i0, .zero #[]]).isSome,
      (intToPtrSiblingAt? [.store #[] ptrToIntE, .store #[] ptrToIntAt9]).isSome,
      (intToPtrSiblingAt? [.store #[] intToPtrE, .store #[] intToPtrE]).isSome) =
      (true, false, false, false) := by
  decide

theorem static_ptrToInt_rejected :
    (idsOf (check (unitG #[{ mkGlob "t" longQ .definition
        (some { typed := .scalar ptrToIntE, flat := #[.zeros 8] }) with align := 8 }] #[])),
      idsOf (check (unitG #[{ mkGlob "t" ipQ .definition
        (some { typed := .scalar intToPtrE, flat := #[.zeros 8] }) with align := 8 }] #[]))) =
      (["slice.init"], []) := by
  decide +kernel

/-- A common definition is admitted; one of a `const` type is refused
(`slice.const-common`), and so is no `const` non-common one. -/
theorem const_common_rejected :
    (idsOf (check (unitG #[{ mkGlob "g" intQ with align := 4, common := true }] #[])),
      idsOf (check (unitG #[{ mkGlob "g" constIntQ with align := 4, common := true }] #[])),
      idsOf (check (unitG #[{ mkGlob "g" constIntQ with align := 4 }] #[]))) = ([], ["slice.const-common"], []) := by
  decide +kernel

/-- The refusal reads `GlobalVar.isCommonDef`, not the raw `common` bit:
hand-built `const` entries with the bit set that are not common
definitions (an initialised definition, a declaration, an internal
tentative definition) are not refused by it. These are the slice's and
the lowering's behaviour on raw entries the frontend does not produce
(its elaboration sets the bit only on eligible entries, and its
`WellTyped` check refuses these); the C link gate still reads the raw
bit. The declaration is given
to `checkGlobal` itself: in a unit, an unused declaration is not
checked. -/
theorem const_common_bit_only :
    (idsOf (check (unitG #[{ mkGlob "g" constIntQ .definition (some { typed := .zero, flat := #[.zeros 4] })
        with align := 4, common := true }] #[])),
      idsOf (VerifiedCC.Frontend.Slice.checkGlobal #[] { mkGlob "g" constIntQ .declaration with align := 4, common := true }).rejections,
      idsOf (check (unitG #[{ mkGlob "g" constIntQ with align := 4, common := true, linkage := .internal }] #[]))) =
      ([], [], []) := by
  decide +kernel

theorem freeFloat_rejected :
    (idsOf (check (unitG #[{ mkGlob "g" intQ .definition
        (some { typed := .zero, flat := #[.zeros 4], freeFloat := some (at_ "t.c") }) with align := 4 }] #[])),
      idsOf (check (unitG #[{ mkGlob "g" intQ .definition
        (some { typed := .zero, flat := #[.zeros 4] }) with align := 4 }] #[]))) = (["slice.init"], []) := by
  decide +kernel

/-- A type with an alignment (an aligned typedef, `Quals.align`) is no
slice type, though it has no C qualifier. -/
theorem aligned_type_rejected :
    idsOf (check (unitG #[{ mkGlob "g" (.mk (.int .int) { align := 16 } none) with align := 16 }] #[])) =
      ["slice.type"] := by
  decide +kernel

/-- GNU `may_alias` (`Quals.mayAlias`, lean-c-frontend#480) is refused
(`Slice.checkMayAlias`, `slice.may-alias`): on an object's type, at any
depth (a pointer's target), with the slice's qualifiers refusing the
type too (`Slice.sliceQuals`, `slice.type`). -/
theorem may_alias_rejected :
    (idsOf (check (unitG #[{ mkGlob "g" (.mk (.int .int) { mayAlias := true } none) with align := 4 }] #[])),
      idsOf (check (unitG #[{ mkGlob "p" (.mk (.pointer (.mk (.int .short) { mayAlias := true } none)) {} none)
        with align := 8 }] #[]))) =
      (["slice.type", "slice.may-alias"], ["slice.type", "slice.may-alias"]) := by
  decide +kernel

/-- A complete structure `S { int a; }` defined with `may_alias`. -/
private def maComp : Composite :=
  { tag := some "S"
    isUnion := false
    members := #[{ name := some "a", type := .mk (.int .int) {} none, offset := 0, align := 4 }]
    size := 4
    align := 4
    complete := true
    hasFlexibleArray := false
    packed := false
    mayAlias := true }

/-- A structure or union of the table defined with `may_alias`
(`Composite.mayAlias`) is refused, used or not. -/
theorem may_alias_composite_rejected :
    idsOf (check { unitG #[] #[] with composites := #[maComp] }) = ["slice.may-alias"] := by
  decide +kernel

/-- `maComp` without the attribute, its member's type `may_alias int`. -/
private def maMemberComp : Composite :=
  { maComp with
    mayAlias := false
    members := #[{ name := some "a", type := .mk (.int .int) { mayAlias := true } none, offset := 0, align := 4 }] }

/-- A member of a table entry whose type has `may_alias` is refused, used
or not, and so is a function whose parameter's type has it. -/
theorem may_alias_member_fn_rejected :
    (idsOf (check { unitG #[] #[] with composites := #[maMemberComp] }),
      (idsOf (check (unit #[mkFn "f" "t.c" .external [.mk (.int .int) { mayAlias := true } none] #[] ret0]))).contains
        "slice.may-alias") =
      (["slice.may-alias"], true) := by
  decide +kernel

#guard ids? "typedef int __attribute__((may_alias)) A; int x; int f(void) { return *(A *)&x; }" ==
  some ["slice.type", "slice.type"]
#guard (ids? "struct __attribute__((may_alias)) S { int a; }; int f(void) { return 0; }") == some ["slice.may-alias"]
#guard (ids? "typedef short __attribute__((may_alias)) S; int f(void) { int x = 0; S *p = (S *)&x; return x; }").map
  (·.contains "slice.may-alias") == some true

/-- The qualifiers slice (milestone 4): `const` and `restrict` at any
level are in (`Slice.sliceQuals`); a `volatile` integer object is
checked as a volatile object (`Slice.volObjTy`, c-2c), and a pointer to
volatile is in (`Slice.volPtrTy`, #1190 (a)), though it has no strict
slice type (`slice?`, whose qualifiers `sliceQuals` refuse `volatile`). -/
theorem qualified_types :
    (idsOf (check (unitG #[{ mkGlob "g" (.mk (.int .int) { const := true } none) with align := 4 },
        { mkGlob "p" (.mk (.pointer (.mk (.int .char) { const := true } none)) { restrict := true } none)
          with align := 8 }] #[])),
      idsOf (check (unitG #[{ mkGlob "v" (.mk (.int .int) { volatile := true } none) with align := 4 }] #[])),
      idsOf (check (unitG #[{ mkGlob "w" (.mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none)
          with align := 8 }] #[])),
      (VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none)).isNone) =
      ([], [], [], true) := by
  decide +kernel

-- From C source: a `const` parameter, a pointer to `const` and the
-- qualification conversion of an argument (C17 6.3.2.3p2), a `const`
-- local and a `restrict` pointer.
#guard ids? "static int len(const char *s) { int n = 0; while (*s) { s++; n++; } return n; }
  int f(char *q, int *restrict r, const int k) { const int z = 3; char *const w = q; *r = z; return len(q) + len(w) + k; }" ==
  some []
-- A pointer to volatile is in (#1190 (a)); a structure with a `const`
-- member stays outside.
#guard ids? "int f(volatile int *p) { return *p; }" == some []
#guard (ids? "struct s { const int a; int b; }; int f(struct s *p) { return p->b; }").map (·.contains "slice.member") ==
  some true
-- The slice forgets qualifiers, so the qualifier constraints are the
-- frontend's, and it refuses their violations before the intake: an
-- implicit `int **` to `const int **` conversion (the pointees are not
-- compatible, C17 6.5.16.1p1), and an assignment to a parameter that is
-- `const` in the definition though not in the prototype (6.5.16p2; the
-- qualifier of the definition's parameter applies in the body, 6.7.6.3p15).
-- Their valid neighbours (`const` on the outer pointee; a read) elaborate.
#guard elab? "int f(int **p) { const int **q = p; return q != 0; }" |>.isNone
-- Dropping the pointee's `const` implicitly (6.5.16.1p1; the explicit
-- cast, `accept/const.c`, is valid).
#guard elab? "int f(const int *p) { int *q = p; return q != 0; }" |>.isNone
#guard elab? "int f(const int *p) { int *q = (int *)p; return q != 0; }" |>.isSome
#guard elab? "int f(int **p) { int *const *q = p; return q != 0; }" |>.isSome
#guard elab? "int f(int *p); int f(int *const p) { p = 0; return 0; }" |>.isNone
#guard elab? "int f(int *p); int f(int *const p) { *p = 0; return 0; }" |>.isSome

/-- The variable length array expression nodes, each alone in a body of
the slice (operands an `int *` and integer constants), each refused for
itself: `sizeof` of a VLA, and pointer addition and subtraction on a
pointer to one. -/
theorem vla_nodes_rejected :
    (idsOf (check (inBody #[.expr (ex (.vlaSizeof intQ (ex (.intConst 4) ulQ)) ulQ)])),
      idsOf (check (withP #[.expr (ex (.vmPtrAdd pV i0 (ex (.intConst 4) ulQ) false) ipQ)])),
      idsOf (check (withP #[.expr (ex (.vmPtrAdd pV i0 (ex (.intConst 4) ulQ) true) ipQ)])),
      idsOf (check (withP #[.expr (ex (.vmPtrDiff pV pV (ex (.intConst 4) ulQ)) (.mk (.int .long) {} none))]))) =
      (["slice.vla"], ["slice.vla"], ["slice.vla"], ["slice.vla"]) := by
  decide +kernel

/-- `return ({ ...; 0; })` in the scope of a VLA (the frontend's `vlaExit`
around the `return`): refused for itself (`vlaExitRetStmtExpr`), as a jump
out of the statement expression would free the arrays though it stays in
their scope (docs/C-SEMANTICS.md, *Not covered, stuck*), besides the
`vlaExit`'s own refusal, also inside a compound literal's initialiser
(`return (int){ ({ goto out; 0; }) };`); `return 0;` there has the
latter only. The returned value is checked beside them (pre-7b-4a), so
the statement expression and the compound literal are refused for
themselves too. -/
def vlaRet (e : Expr) : Program := withP #[.vlaExit #["a"] (.ret (some e))]

theorem vla_ret_stmt_expr_rejected :
    ((check (vlaRet (ex (.stmtExpr #[] #[.goto "out"] (some i0)) intQ))).toList.map (·.message),
      (check (vlaRet (ex (.compoundLit "__lit.0" #[.store #[] (ex (.stmtExpr #[] #[.goto "out"] (some i0)) intQ)])
        intQ))).toList.map (·.message),
      (check (vlaRet i0)).toList.map (·.message)) =
      (["a return whose value has a statement expression, in the scope of a variable length array, is outside the slice: a jump out of the statement expression would free the arrays though it stays in their scope",
        "variable length arrays and variably modified types are outside the slice",
        "a statement expression is outside the slice, except one at statement position with no objects and no value"],
       ["a return whose value has a statement expression, in the scope of a variable length array, is outside the slice: a jump out of the statement expression would free the arrays though it stays in their scope",
        "variable length arrays and variably modified types are outside the slice",
        "compound literals are outside the slice"],
       ["variable length arrays and variably modified types are outside the slice"]) := by
  decide +kernel

/-- `p - q` for `Row **p, **q` (`typedef int Row[n]`; the stride is a
pointer's, so the frontend gives the ordinary `ptrDiff`): refused for
itself (`vmPtrDiffFixed`), as the semantics does not compare the rows'
lengths (C17 6.5.6p3, 6.7.6.2p6); `p - q` for `int **` is an
ordinary pointer subtraction, in the slice. -/
def rowQ : QualType := .mk (.array intQ (.variable "n.0")) {} none
def rowPPQ : QualType := .mk (.pointer (.mk (.pointer rowQ) {} none)) {} none
def ppQ : QualType := .mk (.pointer ipQ) {} none

theorem vm_ptr_diff_fixed_rejected :
    (idsOf (check (withP #[.expr (ex (.ptrDiff (ex (.intConst 0) rowPPQ) (ex (.intConst 0) rowPPQ) 8)
        (.mk (.int .long) {} none))])),
      idsOf (check (withP #[.expr (ex (.ptrDiff (ex (.intConst 0) ppQ) (ex (.intConst 0) ppQ) 8)
        (.mk (.int .long) {} none))]))) =
      (["slice.vla"], []) := by
  decide +kernel

/-- `Slice.check` of pointer subtraction (C17 6.5.6p9, `C.Red.ptrDiff`):
`p - p` for `int *p`, of type `ptrdiff_t` (`long`), is in the slice. Not
of `void *` operands (6.5.6p3; GNU's element size 1), refused at each
operand; nor with an element size of `2 ^ 63` or more
(`Slice.ptrDiffScaleOk`), the largest size below it being admitted.
`Typed`'s own checks are `ptr_diff_typed`. -/
theorem ptr_diff_intake :
    (idsOf (check (withP #[.expr (ex (.ptrDiff pV pV 4) longQ)])),
      idsOf (check (withP #[.expr (ex (.ptrDiff (ex (.intConst 0) vpQ) (ex (.intConst 0) vpQ) 1) longQ)])),
      idsOf (check (withP #[.expr (ex (.ptrDiff pV pV (2 ^ 63)) longQ)])),
      idsOf (check (withP #[.expr (ex (.ptrDiff pV pV (2 ^ 63 - 1)) longQ)]))) =
      ([], ["slice.expr", "slice.expr"], ["slice.expr"], []) := by
  decide +kernel

/-- `Typed` takes the admitted subtraction, and only at `ptrdiff_t`
(`long`), with a positive element size below `2 ^ 63` (`2 ^ 63 - 1`
taken), and only of two pointer operands (an `int` on either side
refused). -/
theorem ptr_diff_typed :
    (VerifiedCC.Frontend.Typed.check (withP #[.expr (ex (.ptrDiff pV pV 4) longQ)]),
      VerifiedCC.Frontend.Typed.check (withP #[.expr (ex (.ptrDiff pV pV 4) intQ)]),
      VerifiedCC.Frontend.Typed.check (withP #[.expr (ex (.ptrDiff pV pV 0) longQ)]),
      VerifiedCC.Frontend.Typed.check (withP #[.expr (ex (.ptrDiff pV pV (2 ^ 63)) longQ)]),
      VerifiedCC.Frontend.Typed.check (withP #[.expr (ex (.ptrDiff pV pV (2 ^ 63 - 1)) longQ)]),
      VerifiedCC.Frontend.Typed.check (withP #[.expr (ex (.ptrDiff (ex (.intConst 0) intQ) pV 4) longQ)]),
      VerifiedCC.Frontend.Typed.check (withP #[.expr (ex (.ptrDiff pV (ex (.intConst 0) intQ) 4) longQ)])) =
      (true, false, false, false, true, false, false) := by
  decide +kernel

/-- An lvalue whose value is discarded without its lvalue conversion (an
expression statement, which a `for` loop's first clause also is, the
loop's third clause, a comma's left operand) is refused (`checkDiscarded`, issue #28: `WellTyped` admits it,
`Typed` does not); each converted is accepted. -/
theorem discarded_lvalue_rejected :
    (idsOf (check (withP #[.expr pLv])),
      idsOf (check (withP #[.for none (some pLv) .break .none])),
      idsOf (check (withP #[.expr (ex (.comma pLv i0) intQ)])),
      idsOf (check (withP #[.expr pV, .for none (some pV) .break .none, .expr (ex (.comma pV i0) intQ)]))) =
      (["slice.discarded-lvalue"], ["slice.discarded-lvalue"], ["slice.discarded-lvalue"], []) := by
  decide +kernel

/-- `void f(void) { return __builtin_trap(); }` -/
private def voidRetTrap : Program :=
  unit #[{ mkFn "f" "t.c" .external [] #[] (.block #[] #[.ret (some (bi .trap #[] voidQ))]) with
    type := .mk voidQ [] false true }]

-- A discarded array decays (C17 6.3.2.1p3; the frontend emits
-- `.arrayDecay`), so it is in, in each discarded context: an expression
-- statement, a `for` loop's first and third clauses, a comma's left operand.
#guard ids? "int f(void) { int a[1] = {0}; a; for (a;;a) break; (a, 0); return 0; }" = some []

private def derefP : Expr := .mk (.deref pV false) intQ .lvalue (at_ "t.c")
private def opAssign (op : ArithOp) (toC fromC : ConvKind) : Expr :=
  ex (.compoundAssign op (.signed 32) derefP i0 intQ toC fromC false) intQ
private def addAssign : ConvKind → ConvKind → Expr := opAssign .add

/-- A compound assignment converts to its computation type by the usual
arithmetic conversions or the integer promotions and back as if by
assignment (`compoundConvOk`, an allowlist of conversion tags that does
not look at the operator; issue #28: `WellTyped` also admits other
tags, such as `.cast`); a byte swap has its operand's type
(`checkBuiltinTy`); `return e` with a `void` `e` is refused
(`[slice.return-void]`). -/
theorem compound_bswap_return_restricted :
    (idsOf (check (withP #[.expr (addAssign .usualArith .assign), .expr (opAssign .shl .intPromotion .assign)])),
      idsOf (check (withP #[.expr (addAssign .usualArith .cast), .expr (addAssign .cast .assign)])),
      idsOf (check (withP #[.expr (addAssign .assign .assign)])),
      idsOf (check (inBody #[.expr (bi (.bswap 64) #[ex (.intConst 0) ulQ] ulQ)])),
      idsOf (check (inBody #[.expr (bi (.bswap 64) #[ex (.intConst 0) ulQ] (.mk (.int .ullong) {} none))])),
      idsOf (check voidRetTrap)) =
      ([], ["slice.expr", "slice.expr"], ["slice.expr"], [], ["slice.builtin"], ["slice.return-void"]) := by
  decide +kernel

/- The frontend's checker refuses the raw node `voidRetTrap`, a
`.ret (some e)` with a `void` `e` (C17 6.8.6.4p1 makes it a constraint
violation; `StmtWT.retSome` asks a non-`void` return type since
lean-c-frontend 521a0a90), as the slice does (`slice.return-void`). From
source the frontend never gives that node: under a GNU dialect
`void f(void) { return __builtin_trap(); }` elaborates to
`__builtin_trap(); return;` (lean-c-frontend#231), and under `-std=c17`
it is refused (`stmt.return-value`). -/
#guard !(Check.checkWellTyped Target.x86_64_linux voidRetTrap matches .ok ())

/-! ### The small constructs the semantics has rules for (PR #176)

Each form the semantics leaves stuck or undefined where C or GCC defines
it (docs/C-SEMANTICS.md, *Small constructs*) is refused here, so no
program the intake accepts reaches it. -/

/-- The rejection identifiers of `check` for a GNU permissive
elaboration (`-fpermissive`, which accepts `i += p`), or `none`. -/
private def idsPerm? (src : String) : Option (List String) :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate { permissive := true } sys tu
  if ds'.any (·.severity == .error) then none else some ((check p).toList.map (·.id))

-- An enumerated parameter: of a definition, and of a declaration a call uses,
-- in the slice since ENUMS.md E3-ii (since E2c a definition binding an
-- `enum e` parameter, wider than a byte, is in the ABI relation's domain,
-- `DefCovered`, so no `slice.abi`).
#guard ids? "enum e { A }; int f(enum e x) { return 0; }" == some []
#guard ids? "enum e { A }; int g(enum e); int f(void) { return g(A); }" == some []
-- GNU `i += p`: an error without `-fpermissive` (which `lean-cc` does not
-- pass), and with it refused, for a narrowing `int` and for a function pointer.
#guard ids? "long f(int *p) { long i = 0; i += p; return i; }" == none
#guard ((idsPerm? "long f(int *p) { long i = 0; i += p; return i; }").map (·.contains "slice.expr")) == some true
#guard ((idsPerm? "int f(int *p) { int i = 0; i += p; return i; }").map (·.contains "slice.expr")) == some true
#guard ((idsPerm? "void g(void); long f(void) { long i = 0; i += g; return i; }").map
  (·.contains "slice.expr")) == some true
-- C23 `nullptr_t`: an object, a volatile one, and a volatile array
-- zero-initialised.
#guard ((ids23? "void f(void) { typeof(nullptr) x = nullptr; (void)x; }").map (·.contains "slice.type")) == some true
-- ... and in signatures: a parameter and a result (decision 72), each
-- refused by the signature check itself (its message names the role).
#guard (sig23? "void f(typeof(nullptr) p) { }").map (·.any (·.startsWith "a parameter of 'f'")) == some true
#guard (sig23? "typeof(nullptr) g(void) { for (;;) ; }").map (·.any (·.startsWith "the result of 'g'")) == some true
#guard ((ids23? "void f(void) { volatile typeof(nullptr) x = nullptr; (void)x; }").map
  (·.contains "slice.type")) == some true
#guard ((ids23? "void f(void) { volatile typeof(nullptr) a[2] = {}; (void)a; }").map
  (·.contains "slice.volatile")) == some true
-- The floating-environment pragmas in a function body (`Step.pragmaS` has
-- no step for them).
#guard ids? "int f(void) {\n#pragma STDC FENV_ACCESS ON\n  return 0; }" == some ["slice.pragma"]
#guard ids? "int f(void) {\n#pragma STDC\tFENV_ACCESS ON\n  return 0; }" == some ["slice.pragma"]
#guard ids23? "int f(void) {\n#pragma STDC FENV_DEC_ROUND FE_DEC_UPWARD\n  return 0; }" == some ["slice.pragma"]
-- `STDC FENV_ROUND` the frontend itself refuses (an error diagnostic), in
-- both dialects, so it never reaches the slice check.
#guard ids23? "int f(void) {\n#pragma STDC FENV_ROUND FE_UPWARD\n  return 0; }" == none
#guard ids? "int f(void) {\n#pragma STDC FENV_ROUND FE_UPWARD\n  return 0; }" == none

/-! ### The floats slice behind its flag (floats PR 3b-1)

`check` is the intake of the language the compiler accepts, pinned to
the floats slice (`checkAt true`, since #692's S3b); `checkAt false` is
the integer slice. `checkAt true` admits floating scalars: `float` and `double` objects, parameters and results, their
arithmetic, comparisons, conversions, truth values, compound assignments
and increments, and since #869 arrays of them, their element accesses
and pointers to them, a structure's or a union's floating array member
included. Qualified ones and the floating builtins stay outside it even
with the flag. -/

/-- Refused by `checkAt false`, accepted by `checkAt true` (`check`). -/
private def floatsOnly (src : String) : Bool :=
  (idsAt? false src).map (fun ids => !ids.isEmpty && ids.all (· ∈ ["slice.type", "slice.expr", "slice.conv"])) == some true &&
    idsAt? true src == some []

#guard floatsOnly "double f(double x, double y) { return x * y + 1.0; }"
#guard floatsOnly "int f(float x) { return x > 0.5f; }"
#guard floatsOnly
  "double g; float h = 1.5f; int f(int i) { double d = i; d += 2.0; d++; g = d; return (int)d + (h < g); }"
#guard floatsOnly
  "float f(double x) { if (x) return (float)x; while (x < 3.0) x = x + 1.0; return x != 0.0 && !x ? 1 : -x; }"
#guard floatsOnly "double g(double); double f(float x) { return g(x); }"
#guard floatsOnly "int f(double x) { int i = 0; i += x; i++; return i; }"
#guard floatsOnly "int f(double x) { return (int)x % 2; }"
-- Floating constants read nothing (`Expr.readsNothing`): designators out
-- of layout order with them are no `slice.init-order`, nor a range of one
-- a `slice.range`.
#guard idsAt? true "double f(void) { double a[2] = {[1] = 1.0, [0] = 2.0}; return a[0]; }" == some []
#guard idsAt? true "double f(void) { double a[3] = {[0 ... 2] = 1.5}; return a[1]; }" == some []
/-- A replicated floating operation is refused (`Expr.floatValued`):
each of its evaluations may give its own NaN. -/
theorem range_float_op_rejected : True := by
  run_tac do
    -- Exactly the replication refusal: no range temporary.
    let r := idsAt? true "struct S { double x; }; double f(void) { struct S a[2] = {[0 ... 1].x = 0.0 / 0.0}; return a[1].x; }"
    unless r == some ["slice.range"] do throwError m!"got {repr r}"
    -- One store left after the override: one evaluation, accepted.
    let r1 := idsAt? true "struct S { double x; }; double f(void) { struct S a[2] = {[0 ... 1].x = 0.0 / 0.0, [1].x = 2.0}; return a[0].x; }"
    unless r1 == some [] do throwError m!"one store left: got {repr r1}"
    let r2 := idsAt? true "int f(void) { int a[2] = {[0 ... 1] = (int)(0.0 + 1.0)}; return a[1]; }"
    unless r2 == some ["slice.range"] do throwError m!"under a conversion: got {repr r2}"
    let r3 := idsAt? true "struct S { double x; }; double f(void) { struct S a[2] = {[0 ... 1].x = 1.5}; return a[1].x; }"
    unless r3 == some [] do throwError m!"a constant: got {repr r3}"
    let r4 := idsAt? true "int f(void) { int a[2] = {[0 ... 1] = (int)((double)0 + (double)1)}; return a[1]; }"
    unless r4 == some ["slice.range"] do throwError m!"no floating constant: got {repr r4}"
    -- `!` takes its floating operand unconverted: the addition is found
    -- as an operation.
    let r5 := idsAt? true "int f(void) { int a[2] = {[0 ... 1] = !((double)0 + (double)1)}; return a[1]; }"
    unless r5 == some ["slice.range"] do throwError m!"under '!': got {repr r5}"
    -- A conversion from a floating constant, and a floating comparison,
    -- with no floating operation.
    let r6 := idsAt? true "int f(void) { int a[2] = {[0 ... 1] = (int)1.0}; return a[1]; }"
    unless r6 == some ["slice.range"] do throwError m!"a conversion: got {repr r6}"
    let r7 := idsAt? true "int f(void) { int a[2] = {[0 ... 1] = (0.0 == 1.0)}; return a[1]; }"
    unless r7 == some ["slice.range"] do throwError m!"a comparison: got {repr r7}"
    -- `!` of a floating constant: an integer result, accepted.
    let r8 := idsAt? true "int f(void) { int a[2] = {[0 ... 1] = !1.5}; return a[1]; }"
    unless r8 == some [] do throwError m!"'!' of a constant: got {repr r8}"
    -- The integer slice (`checkAt false`; the shipped check is
    -- `checkAt true` since #692's S3b) refuses only its floating
    -- constants, not the range.
    let r9 := idsAt? false "int f(void) { int a[2] = {[0 ... 1] = !1.5}; return a[1]; }"
    unless r9 == some ["slice.expr", "slice.expr"] do throwError m!"'!' of a constant, floats off: got {repr r9}"
    -- A floating result with no floating operation, comparison or
    -- conversion in it: the result type alone.
    let r10 := idsAt? true "struct S { double x; }; double f(void) { struct S a[2] = {[0 ... 1].x = (1 ? 1.5 : 2.5)}; return a[1].x; }"
    unless r10 == some ["slice.range"] do throwError m!"a floating conditional: got {repr r10}"
    -- A floating negation under `!`.
    let r9 := idsAt? true "int f(void) { int a[2] = {[0 ... 1] = !-1.5}; return a[1]; }"
    unless r9 == some ["slice.range"] do throwError m!"'!' of a negation: got {repr r9}"
  trivial
-- A `double` global's initialiser of a unique value is in the floats
-- slice (`DataItem.inSlice`: `float64`), one C does not fix (`0.0 / 0.0`,
-- whose NaN's sign and payload are unspecified) is not.
#guard idsAt? true "double g = -0.0; int f(void) { return 0; }" == some []
#guard (idsAt? true "double g = 0.0 / 0.0; int f(void) { return 0; }").map (·.contains "slice.init") == some true
-- Arrays of `float` and `double` and pointers to them (#869): in the
-- floats slice, and in the integer slice too as storage and addresses,
-- whose floating values stay outside it (`Typed.nodeF`).
#guard idsAt? true "double a[2]; int f(void) { return 0; }" == some []
#guard idsAt? false "double a[2]; int f(void) { return 0; }" == some []
#guard idsAt? true "float m[2][3]; float *p = &m[1][2]; double *q[4]; int f(void) { return 0; }" == some []
#guard idsAt? true "double f(double *p, int i) { double a[3] = {1.0, 2.0, 3.0}; p[i] = a[1]; return *p; }" == some []
#guard idsAt? true "int f(double *p, double *q) { return (int)(q - p) + (p < q); }" == some []
#guard idsAt? true "double f(void) { double m[2][2]; double (*r)[2] = m; r[1][0] = 1.0; return m[1][0]; }" == some []
-- Since #870 a floating pointee, element or scalar with the slice's
-- qualifiers (`sliceQuals`: `const`, `restrict`) is in the floats slice.
#guard idsAt? true "int f(const double *p) { return 0; }" == some []
#guard idsAt? true "const double a[2] = {1.0, 2.0}; int f(void) { return 0; }" == some []
#guard idsAt? true "int f(const float *p) { return 0; }" == some []
#guard idsAt? true "const float a[2] = {1.0f, 2.0f}; int f(void) { return 0; }" == some []
#guard idsAt? true "double f(const double *p, int n) { double s = 0.0; for (int i = 0; i < n; i++) s += p[i]; return s; }" == some []
#guard idsAt? true "double f(const double x) { const double y = x * 2.0; return y; }" == some []
#guard idsAt? true "float f(const float *restrict p) { return *p; }" == some []
#guard idsAt? true "static const double t[2] = {0.5, -0.5}; double f(int i) { return t[i]; }" == some []
-- A `const` member stays refused at every member type (`Slice.memberOk`,
-- docs/design/SLICES.md, *Writability*), a floating one included.
#guard idsAt? true "struct A { const double p; char c; }; double f(struct A *a) { return a->p; }" == some ["slice.member"]
-- A floating member read through a pointer to a `const` structure.
#guard idsAt? true "struct A { double p; char c; }; double f(const struct A *a) { return a->p; }" == some []
#guard idsAt? true "const double *f(double *p) { return p; }" == some []
-- Still refused: `volatile` floating types (#1004), an aligned floating
-- typedef, and `long double`.
#guard (idsAt? true "int f(long double *p) { return 0; }").map (·.contains "slice.type") == some true
#guard (idsAt? true "long double a[2]; int f(void) { return 0; }").map (·.contains "slice.type") == some true
#guard (idsAt? true "int f(volatile double *p) { return 0; }").map (·.contains "slice.type") == some true
#guard (idsAt? true "double f(void) { volatile double x = 1.0; return x; }").map (·.contains "slice.volatile") == some true
#guard (idsAt? true "volatile float a[2]; int f(void) { return 0; }") == some ["slice.volatile"]
-- The scalar `float` arm on its own (Codex #1016 round 6).
#guard (idsAt? true "float f(void) { volatile float x = 1.0f; return x; }").map (·.contains "slice.volatile") == some true
-- A store through a `const` floating lvalue is a constraint violation the
-- frontend reports (C17 6.3.2.1p1, 6.5.16p2), whatever the pointee's
-- object; through a plain one it elaborates (Codex #1016 round 6).
#guard (elab? "void f(const double *p) { *p = 1.0; }").isNone
#guard (elab? "void f(const float *p) { p[0] = 1.0f; }").isNone
#guard (elab? "void f(double *p) { *p = 1.0; }").isSome
#guard (idsAt? true "int f(const volatile double *p) { return 0; }").map (·.contains "slice.type") == some true
#guard (idsAt? true "typedef double ad __attribute__((aligned(16))); ad x; int f(void) { return 0; }").map (·.contains "slice.type") == some true
-- Each of the four type messages names the GNU type-alignment
-- restriction, the cause of these refusals, for an aligned typedef and
-- for an alignment at a pointer declarator: an object of the type
-- (`checkObjTy`, whose message also lists the structures and their
-- arrays) and a pointer to it as a parameter's type (`checkTy`), each
-- checker at both flags.
#guard ["typedef double ad __attribute__((aligned(16))); ad x; int f(void) { return 0; }",
    "typedef double ad __attribute__((aligned(16))); int f(ad *p) { return p != 0; }",
    "double * __attribute__((aligned(16))) q; int f(void) { return 0; }",
    "int f(double * __attribute__((aligned(16))) *p) { return p != 0; }"].all fun src =>
  [true, false].all fun fl => match elab? src with
    | some p => let rs := (checkAt fl p).toList.filter (·.id == "slice.type")
        !rs.isEmpty && rs.all (·.message.endsWith "not volatile, not realigned by a GNU aligned attribute on a typedef or pointer declarator, not GNU may_alias)")
    | none => false
#guard [true, false].all fun fl =>
  match elab? "typedef double ad __attribute__((aligned(16))); int f(ad *p) { ad *q = p; return q != 0; }" with
  | some p => let ms := ((checkAt fl p).toList.filter (·.id == "slice.type")).map (·.message)
      ms.any (·.contains "to any depth, of them") && ms.any (!·.contains "to any depth, of them")
  | none => false
-- An aligned structure type (the attribute on its tag, kept in its
-- layout) and an aligned typedef of the natural alignment (dropped) are
-- in the slice: the clause names only the realignments kept in the
-- qualifiers (Codex #1016 round 5).
#guard idsAt? true "struct S { long x[2]; } __attribute__((aligned(16))); struct S a; int f(struct S *p) { return p == &a; }" == some []
#guard idsAt? false "struct S { long x[2]; } __attribute__((aligned(16))); struct S a; int f(struct S *p) { return p == &a; }" == some []
#guard idsAt? true "typedef double D __attribute__((aligned(8))); const D a[2]; int f(void) { return 0; }" == some []
-- Each checker on its own (Codex #1016 round 5), for each spelling: an
-- aligned typedef's `double`, a pointer to it, and a pointer realigned at
-- its declarator, at both flags. `checkTy` refuses each with its message
-- (no structures), `checkObjTy` with its own (structures and their
-- arrays), both with the alignment clause.
#guard [QualType.mk (.float .double) { align := 16 } none,
    .mk (.pointer (.mk (.float .double) { align := 16 } none)) {} none,
    .mk (.pointer dblQ) { align := 16 } none].all fun q => [true, false].all fun fl =>
  let t := (checkTy #[] (at_ "t.c") "x" q fl).rejections.toList.map (·.message)
  let o := (checkObjTy #[] (at_ "t.c") "x" q fl).rejections.toList.map (·.message)
  !t.isEmpty && !o.isEmpty &&
    (t ++ o).all (·.endsWith "not volatile, not realigned by a GNU aligned attribute on a typedef or pointer declarator, not GNU may_alias)") &&
    t.all (!·.contains "to any depth, of them") && o.all (·.contains "to any depth, of them")
-- Off the floats slice, qualified floating arrays and pointees are
-- storage and addresses as the unqualified ones are (#869's Q1), and a
-- floating element's designator is refused even under `&`.
#guard idsAt? false "const double *f(void) { static const double a[2]; return a + 1; }" == some []
-- and `Typed` admits them too (Codex #1016 round 5).
#guard (elab? "const double *f(void) { static const double a[2]; return a + 1; }").map
  (VerifiedCC.Frontend.Typed.checkAt false) == some true
#guard (elab? "static const double a[2][3]; int f(void) { const double (*p)[3] = a; return p + 1 != a; }").map
  (VerifiedCC.Frontend.Typed.checkAt false) == some true
#guard idsAt? false "const double *f(void) { static const double a[2]; return &a[1]; }" == some ["slice.type"]
-- `&*p` of a pointer to `const double`, null included (C17 6.5.3.2p3).
#guard idsAt? true "const double *f(const double *p) { return &*p; } const double *g(void) { return f(0); }" == some []
-- Rows of a qualified floating array (Codex #1016 round 3): the decay to
-- `const double (*)[3]` and row arithmetic are admitted at either flag; an
-- element read needs the floats slice (C17 6.3.2.1p3, 6.7.6.2p3).
#guard idsAt? false "static const double a[2][3]; int f(void) { const double (*p)[3] = a; return p + 1 != a; }" == some []
#guard idsAt? true "static const double a[2][3]; int f(void) { const double (*p)[3] = a; return p + 1 != a; }" == some []
#guard idsAt? true "static const double a[2][3]; double f(void) { const double (*p)[3] = a; return p[1][2]; }" == some []
#guard idsAt? false "static const double a[2][3]; int f(void) { const double (*p)[3] = a; (void)p[1][2]; return 0; }" == some ["slice.type"]
#guard idsAt? true "static const double a[2][3]; int f(void) { const double (*p)[3] = a; (void)p[1][2]; return 0; }" == some []
-- A zero-length innermost dimension (GNU C), of either format.
#guard (idsAt? true "float a[2][0]; int f(void) { return 0; }").map (·.contains "slice.type") == some true
#guard (idsAt? true "double a[2][0]; int f(void) { return 0; }").map (·.contains "slice.type") == some true
#guard (idsAt? true "float a[0]; int f(void) { return 0; }").map (·.contains "slice.type") == some true
-- Off the floats slice, an element's value is refused, even discarded
-- in a function with no other floating value; an address formed by
-- arithmetic or decay is not, but a floating element's designator is
-- refused even under `&` (`checkExpr` checks it with `checkObjTy`).
#guard idsAt? false "int f(double *p) { (void)*p; return 0; }" == some ["slice.type"]
#guard idsAt? true "int f(double *p) { (void)*p; return 0; }" == some []
#guard idsAt? false "double *f(void) { static double a[2]; return a + 1; }" == some []
#guard idsAt? false "double *f(void) { static double a[2]; return &a[1]; }" == some ["slice.type"]
#guard idsAt? false "double *f(double *p) { return &*p; }" == some ["slice.type"]
#guard idsAt? true "double *f(void) { static double a[2]; return &a[1]; }" == some []
-- A conversion to a floating pointer from a character array (`c17-129`'s
-- floating destination, Q3: no refusal), and the read of such a buffer
-- as a `double` (`c17-3`, more defined than C17).
#guard idsAt? false "int f(void) { unsigned char b[8]; double *p = (double *)b; return p != 0; }" == some []
#guard idsAt? true "int f(void) { unsigned char b[8]; double *p = (double *)b; return p != 0; }" == some []
#guard idsAt? true "int f(void) { unsigned char b[8]; float *p = (float *)b; return p != 0; }" == some []
#guard idsAt? true "int f(void) { unsigned char buf[16] = {0}; double *p = (double *)buf; return *p == 0.0; }" == some []
-- A structure's or a union's floating array member: defined, initialised,
-- and since #869 its elements read and written through `double *`.
#guard ids? "struct S { double a[2]; }; struct S s = {{1.0, 2.0}}; int f(void) { return sizeof s.a; }" == some []
#guard ids? "union U { double a[2]; int i; }; union U u = {{1.0, 2.0}}; int f(void) { return sizeof u.a; }" == some []
#guard ids? "struct S { double a[2]; }; struct S s; double f(void) { return s.a[0]; }" == some []
#guard ids? "union U { double a[2]; int i; }; union U u; double f(int i) { u.a[i] = 1.5; return u.a[1 - i]; }" == some []
-- A file-scope `STDC FENV_ROUND` with the default or dynamic direction:
-- admitted, the rounding left the default.
#guard ids? "#pragma STDC FENV_ROUND FE_DYNAMIC\ndouble f(double x) { return x + 1.0; }" == some []
#guard ids? "#pragma STDC FENV_ROUND FE_TONEAREST\ndouble f(double x) { return x + 1.0; }" == some []
-- With `FENV_ACCESS ON`: `FE_DYNAMIC` elaborates, and the slice refuses the
-- access directive (`slice.fenv`); `FE_TONEAREST` with access on, in
-- either order, is the frontend's own error (`unsupported.pragma`).
#guard ids? "#pragma STDC FENV_ACCESS ON\n#pragma STDC FENV_ROUND FE_DYNAMIC\nint f(void) { return 0; }" == some ["slice.fenv"]
#guard ["#pragma STDC FENV_ACCESS ON\n#pragma STDC FENV_ROUND FE_TONEAREST\nint f(void) { return 0; }",
    "#pragma STDC FENV_ROUND FE_TONEAREST\n#pragma STDC FENV_ACCESS ON\nint f(void) { return 0; }"].all fun src =>
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  let (_, ds') := Elab.elaborate {} sys tu
  let bad (d : Diagnostic) := d.severity == .error && d.id == "unsupported.pragma"
  ds.any bad || ds'.any bad
#guard idsAt? true "int f(double *p) { return 0; }" == some []
#guard idsAt? true "const double c = 2.0; double f(void) { return c; }" == some []
#guard idsAt? true "double f(double x) { return __builtin_fabs(x); }" == some ["slice.expr"]
-- `fabsf` and `fabsl` are the same node at `float` and `long double`
-- (lean-c-frontend#230), refused as `fabs` is (`slice.expr`,
-- tests/intake/reject/builtin-fabsf.c); `fabs` on `double` keeps its
-- refusal and no other.
#guard idsAt? true "float f(float x) { return __builtin_fabsf(x); }" == some ["slice.expr"]
#guard (elab? "long double f(long double x) { return __builtin_fabsl(x); }").map (fun p =>
  (checkAt true p).toList.any (fun r => r.id == "slice.expr" && r.message == "the floating builtins are outside the slice"))
  == some true
-- The builtins with nodes the semantics has no rule for: the roundings to
-- an integral value, `copysign` and Clang's elementwise minimum and
-- maximum (`slice.builtin`; tests/intake/reject/builtin-rounding.c and
-- builtin-copysign.c).
-- With the exact messages that tests/tracker_test.py classifies.
#guard (elab? "double f(double x) { return __builtin_floor(x); }").map (fun p =>
  (checkAt true p).toList.map (fun r => (r.id, r.message))) == some [("slice.builtin",
  "__builtin_floor, __builtin_ceil, __builtin_trunc, __builtin_round, __builtin_rint and their variants are outside the slice")]
#guard idsAt? true "double f(double x) { return __builtin_rint(x); }" == some ["slice.builtin"]
#guard (elab? "double f(double x, double y) { return __builtin_copysign(x, y); }").map (fun p =>
  (checkAt true p).toList.map (fun r => (r.id, r.message))) ==
  some [("slice.builtin", "__builtin_copysign and its variants are outside the slice")]
#guard (ExprNode.forbidden? (.builtin (.elementwise .minimum) #[] "__builtin_elementwise_minimum" false)).map (·.1)
  == some "slice.builtin"
#guard (ExprNode.forbidden? (.builtin (.toIntegral .trunc) #[] "__builtin_truncf" false)).map (·.1)
  == some "slice.builtin"
-- The same from source: `__builtin_truncf` at `float`, and an elementwise
-- minimum, which the frontend elaborates only with its option
-- (`Options.elementwiseBuiltins`).
#guard (elab? "float f(float x) { return __builtin_truncf(x); }").map (fun p =>
  (checkAt true p).toList.any (·.id == "slice.builtin")) == some true
#guard (elabEw? "double f(double x, double y) { return __builtin_elementwise_minimum(x, y); }").map
  (fun p => (checkAt true p).toList.map (fun r => (r.id, r.message))) ==
  some [("slice.builtin", "the elementwise minimum and maximum builtins are outside the slice")]

/-- The refusals of the lean-c-frontend#228, #230 and #195 nodes, on the
nodes themselves: a call flagged as generated (`slice.atomic`; the same
call unflagged is not refused), and every rounding to an integral value,
`copysign` and every elementwise minimum and maximum (`slice.builtin`),
with either value of the node's `FENV_ACCESS` flag (`slice.builtin` comes
before `slice.fenv`). Both values are set on every constructor here; from
source the frontend sets the flag only on its floating operations
(`Builtin.floatingOp`: the roundings and the elementwise ones, not
`copysign`). -/
theorem new_nodes_forbidden :
    ((ExprNode.forbidden? (.call (.mk (.var (.global "__atomic_load" none)) intQ .rvalue (at_ "t.c")) #[] default false)).map (·.1),
      (ExprNode.forbidden? (.call (.mk (.var (.global "__atomic_load" none)) intQ .rvalue (at_ "t.c")) #[] default true)).map (·.1),
      ([IntegralOp.floor, .ceil, .trunc, .round, .rint].flatMap fun o => [false, true].map fun fe =>
        (ExprNode.forbidden? (.builtin (.toIntegral o) #[] "" fe)).map (·.1)),
      ([false, true].map fun fe => (ExprNode.forbidden? (.builtin .copysign #[] "__builtin_copysign" fe)).map (·.1)),
      ([MinMaxOp.minimum, .maximum, .minimumNumber, .maximumNumber].flatMap fun o => [false, true].map fun fe =>
        (ExprNode.forbidden? (.builtin (.elementwise o) #[] "" fe)).map (·.1))) =
    (none, some "slice.atomic", List.replicate 10 (some "slice.builtin"), List.replicate 2 (some "slice.builtin"),
      List.replicate 8 (some "slice.builtin")) := by
  decide +kernel

/-- An isolated `checkGlobal` input, not a C object: a global `int g`
whose initialiser records `n` elements of a flexible array member
(`GlobalInit.flexCount`; an `int` has no such member, C17 6.7.2.1p18).
The elaborated-source guards above cover real structures. -/
private def flexG (n : Nat) : GlobalVar :=
  { name := "g", symbol := "g", type := intQ, linkage := .external, status := .definition, threadLocal := false,
    align := 4, loc := at_ "t.c", init := some { typed := .string #[104, 105, 0], flat := #[], flexCount := n } }

/-- GCC's static initialiser of a flexible array member is refused
(`slice.init`) from one element on, and not with none. -/
theorem flex_init_rejected :
    (idsOf (checkGlobal #[] (flexG 1)).rejections, idsOf (checkGlobal #[] (flexG 2)).rejections,
      idsOf (checkGlobal #[] (flexG 0)).rejections) =
    (["slice.init"], ["slice.init"], []) := by
  decide +kernel

/-! GNU labels as values (lean-c-frontend#283): the address of a label
(`ExprNode.labelAddr`), a computed `goto` (`Stmt.computedGoto`), a label
address in a flattened static initialiser (`DataItem.labelAddr`) and an
object that records the function whose label its initialiser takes
(`GlobalVar.labelOwner`) are each refused: the statement under
`slice.computed-goto`, the other three under `slice.label-address`
(tests/intake/reject/label-address.c, computed-goto.c and
label-address-static.c). -/

private def labelMsg : String := "the address of a label ('&&label', a GNU extension) is outside the slice"
private def gotoMsg : String := "a computed goto ('goto *', a GNU extension) is outside the slice"

#guard (elab? "void *f(void) { L: return &&L; }").map (fun p =>
  (check p).toList.map (fun r => (r.id, r.message))) == some [("slice.label-address", labelMsg)]
-- A computed goto whose operand is a parameter: no label's address is
-- taken, and the statement alone is refused.
#guard (elab? "int f(void *p) { goto *p; }").map (fun p =>
  (check p).toList.map (fun r => (r.id, r.message))) == some [("slice.computed-goto", gotoMsg)]
-- A label's address as the operand: the statement's refusal is the only
-- one (`checkStmt` does not check the operand).
#guard (elab? "int f(void) { goto *&&L; L: return 0; }").map (fun p =>
  (check p).toList.map (fun r => (r.id, r.message))) == some [("slice.computed-goto", gotoMsg)]
-- The frontend's own nodes for the dispatch table of a computed goto: the
-- lifted `static` records its function and has label addresses in its
-- flattened initialiser.
#guard (elab? "int f(int i) { static void *const t[] = { &&A, &&B }; goto *t[i]; A: return 1; B: return 2; }").map
  (fun p => p.globals.toList.map fun g =>
    (g.labelOwner, g.init.map fun i => i.flat.toList.filter fun | .labelAddr .. => true | _ => false)) ==
  some [(some "f", some [.labelAddr "f" "A", .labelAddr "f" "B"])]
-- A label's address as a truth value: the frontend folds it to 1 (a
-- label's address is never null), so the flattened initialiser has no
-- label address, and the object's `labelOwner` is what the intake refuses
-- it for besides the typed initialiser's node. Through `lean-cc` the
-- driver's `_Bool` initialiser check refuses this program first.
#guard (elab? "int f(void) { static _Bool b = &&L; L: return b; }").map (fun p =>
  p.globals.toList.map fun g =>
    (g.labelOwner, g.init.map (fun i => i.flat.any fun | .labelAddr .. => true | _ => false),
      (checkGlobal #[] g).rejections.toList.map (·.message))) ==
  some [(some "f", some false,
    ["the initialiser of the global 'b' takes the address of a label ('&&label', a GNU extension), outside the slice",
     labelMsg])]

-- A computed goto's operand is walked: its string literal survives
-- `prune` (`stmtStrs`; the literal is as the compiler emits it, so no
-- `slice.string`), and `Stmt.anyNode` sees it; a system header's static
-- object named only there is kept with the function (`C.stmtRefs`), so
-- the kept unit passes the frontend's checker.
#guard (intake? "void f(int n) { goto *(\"ab\" + n % 2); }").map (fun r =>
  (r.1.contains "slice.string", r.1.contains "slice.computed-goto")) == some (false, true)
#guard (elab? "void f(int n) { goto *(\"ab\" + n % 2); }").map (fun p =>
  (prune (fun _ => false) p).strings.size) == some 1
#guard Stmt.anyNode (fun | .stringLit _ => true | _ => false)
  (.computedGoto (.mk (.stringLit "s") (.mk (.pointer intQ) {} none) .rvalue (at_ "t.c")))
#guard (intakeWT? ("# 1 \"/usr/include/h.h\" 1 3\nstatic void *hp;\n# 2 \"t.c\" 2\nvoid f(void) { goto *hp; }\n")).map
  (fun (ids, wt) => (ids.contains "slice.computed-goto", wt)) == some (true, true)

/-- Isolated `checkGlobal` inputs, not C objects: an `int` global that
records a label owner and has no initialiser, and one whose flattened
initialiser is a label address with no typed node and no owner. -/
private def labelOwnerG : GlobalVar :=
  { name := "g", symbol := "g", type := intQ, linkage := .external, status := .definition, threadLocal := false,
    align := 4, loc := at_ "t.c", labelOwner := some "f" }
private def labelDataG : GlobalVar :=
  { name := "g", symbol := "g", type := .mk (.pointer (.mk .void {} none)) {} none, linkage := .external,
    status := .definition, threadLocal := false, align := 8, loc := at_ "t.c",
    init := some { typed := .zero, flat := #[.labelAddr "f" "L"] } }

/-- Each of the four is refused on its own: the node (`forbidden?`), the
statement (`checkStmt`, whatever its operand), the owner, and the flattened
item (with the generic `slice.init`, as `DataItem.inSlice` is false for
it). -/
theorem label_values_rejected :
    ((ExprNode.forbidden? (.labelAddr "f" "L")).map (·.1),
      idsOf (checkStmt #[] (at_ "t.c") (.computedGoto (.mk (.intConst 0) intQ .rvalue (at_ "t.c")))).rejections,
      idsOf (checkGlobal #[] labelOwnerG).rejections, idsOf (checkGlobal #[] labelDataG).rejections,
      idsOf (checkGlobal #[] { labelOwnerG with labelOwner := none }).rejections) =
    (some "slice.label-address", ["slice.computed-goto"], ["slice.label-address"],
      ["slice.label-address", "slice.init"], []) := by
  decide +kernel

#guard idsAt? true "int f(double x) { _Bool b = 0; b += x; return b; }" == some ["slice.expr"]
-- With floats, `#pragma STDC FENV_ACCESS` at file scope is refused in
-- any state (`fenvPragmas`): the frontend does not flag an implicit truth
-- test (`!x`) in its scope. Without floats the flags suffice.
#guard (idsAt? true "#pragma STDC FENV_ACCESS ON\ndouble x; int f(void) { return !x; }").map
  (·.contains "slice.fenv") == some true
#guard idsAt? true "#pragma STDC FENV_ACCESS OFF\nint f(double x) { return x > 1.0; }" == some ["slice.fenv"]
#guard (idsAt? true "#pragma STDC\tFENV_ACCESS ON\ndouble x; int f(void) { return !x; }").map
  (·.contains "slice.fenv") == some true
#guard idsAt? false "#pragma STDC FENV_ACCESS OFF\nint f(int x) { return x + 1; }" == some []
-- An array member of a structure may be of a floating type, and its
-- elements initialised (stores at their offsets); since #869 an
-- expression on them (`s.a[0]`, through a `float *`) is in the slice.
#guard idsAt? true "struct S { float a[2]; }; int f(void) { struct S s = {{1.0f, 2.0f}}; return 0; }" == some []
#guard idsAt? true "struct S { float a[2]; }; int f(void) { struct S s = {{1.0f, 2.0f}}; return s.a[0] > 0; }" == some []

-- Conversions between an enumerated and a floating type are in the
-- floats slice since docs/design/ENUMS.md E3-i, as with `unsigned` for the
-- enumerated type (docs/C-SEMANTICS.md, *Conversions*); an enumerated
-- parameter too since E3-ii.
#guard idsAt? true "double f(unsigned x) { return x; }" == some []
#guard idsAt? true "enum e { A }; double f(enum e x) { return x; }" == some []
#guard idsAt? true "enum e { A }; double f(void) { enum e x = A; return x; }" == some []
#guard idsAt? true "int f(void) { return (unsigned)2.5 == 1; }" == some []
#guard idsAt? true "enum e { A, B }; int f(void) { return (enum e)2.5 == B; }" == some []

/-- **The pin** (`check` is `checkAt true`, #692): a function with a
`double` local is refused without floats and accepted by the intake of
the language the compiler accepts. -/
theorem float_unit_rejected :
    (idsOf (checkAt false (unit #[mkFn "f" "t.c" .external []
        #[{ name := "d", type := dblQ, align := 8, loc := at_ "t.c" }] ret0])),
      idsOf (check (unit #[mkFn "f" "t.c" .external []
        #[{ name := "d", type := dblQ, align := 8, loc := at_ "t.c" }] ret0]))) = (["slice.type"], []) := by
  decide +kernel

/-- **Pointers to floating types** (#869): `double *`, `float **` and
`double (*)[3]` are slice types (`QualType.elem?`'s floating case);
and since #870 `const double *`; `long double *` and `volatile double *`
are not. -/
theorem flt_ptr_slice :
    (VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer dblQ) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[]
        (.mk (.pointer (.mk (.pointer (.mk (.float .float) {} none)) {} none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.array dblQ (.fixed 3)) {} none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .longDouble) {} none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .double) { const := true } none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .double) { volatile := true } none)) {} none)) =
      (some (.ptr (.flt .double)), some (.ptr (.ptr (.flt .float))), some (.ptr (.arr (.flt .double) 3)), none,
        some (.ptr (.flt .double)), none) := by
  decide

/-- **Arrays of floating types** (#869): `double [2]` and `float [2][3]`
are object types (`QualType.object?`'s floating cases), a scalar `double`
and `long double [2]` are not. -/
theorem flt_array_object :
    (VerifiedCC.Frontend.Slice.QualType.object? #[] (.mk (.array dblQ (.fixed 2)) {} none),
      VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.array (.mk (.float .float) {} none) (.fixed 3)) {} none) (.fixed 2)) {} none),
      VerifiedCC.Frontend.Slice.QualType.object? #[] dblQ,
      VerifiedCC.Frontend.Slice.QualType.object? #[] (.mk (.array (.mk (.float .longDouble) {} none) (.fixed 2)) {} none)) =
      (some (.flt .double, 2), some (.flt .float, 6), none, none) := by
  decide

/-- **Qualified floating types** (#870): a floating scalar, element or
pointee with the slice's qualifiers (`sliceQuals`: `const`, `restrict`)
is in the floats slice, its kind and element type those of the
unqualified type; `volatile` (#1004) and an alignment of an aligned
typedef are not. -/
theorem flt_quals_slice :
    (VerifiedCC.Frontend.Slice.QualType.flt? (.mk (.float .double) { const := true } none) == some .double &&
      VerifiedCC.Frontend.Slice.QualType.flt? (.mk (.float .float) { const := true, restrict := true } none) == some .float &&
      (VerifiedCC.Frontend.Slice.QualType.flt? (.mk (.float .double) { volatile := true } none)).isNone &&
      (VerifiedCC.Frontend.Slice.QualType.flt? (.mk (.float .float) { volatile := true } none)).isNone &&
      (VerifiedCC.Frontend.Slice.QualType.flt? (.mk (.float .double) { align := 16 } none)).isNone &&
      (VerifiedCC.Frontend.Slice.QualType.flt? (.mk (.float .float) { const := true, align := 16 } none)).isNone) = true ∧
    (VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.float .double) { const := true } none) (.fixed 2)) {} none),
      VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.float .float) { volatile := true } none) (.fixed 2)) {} none),
      VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.float .double) { volatile := true } none) (.fixed 2)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .float) { const := true } none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .float) { volatile := true } none)) {} none)) =
      (some (.flt .double, 2), none, none, some (.ptr (.flt .float)), none) ∧
    (VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .double) { const := true } none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .double) { align := 16 } none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.slice? #[] (.mk (.pointer (.mk (.float .float) { align := 16 } none)) {} none),
      VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.float .double) { align := 16 } none) (.fixed 2)) {} none)) =
      (some (.ptr (.flt .double)), none, none, none) ∧
    (VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.float .float) { const := true } none) (.fixed 3)) {} none),
      VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.array (.mk (.float .double) { const := true } none) (.fixed 3)) {} none) (.fixed 2)) {} none),
      VerifiedCC.Frontend.Slice.QualType.object? #[]
        (.mk (.array (.mk (.float .float) { align := 16 } none) (.fixed 2)) {} none)) =
      (some (.flt .float, 3), some (.flt .double, 6), none) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- An array object of a floating type (a global or a standalone local,
whose alignment `checkAlign` checks) has its element's alignment, or 16
from 16 bytes (`checkAlign`, reading `Ty.size` of `Ty.flt`, #869); an
array member's offset is its structure's layout's, not this. -/
theorem flt_array_align :
    ((checkAlign #[] (at_ "t.c") "a" (.mk (.array dblQ (.fixed 1)) {} none) 8 true).rejections.isEmpty,
      (checkAlign #[] (at_ "t.c") "a" (.mk (.array dblQ (.fixed 2)) {} none) 16 true).rejections.isEmpty,
      (checkAlign #[] (at_ "t.c") "a" (.mk (.array (.mk (.float .float) {} none) (.fixed 1)) {} none) 4 true).rejections.isEmpty,
      (checkAlign #[] (at_ "t.c") "a" (.mk (.array dblQ (.fixed 1)) {} none) 4 true).rejections.isEmpty) =
      (true, true, true, false) := by
  decide

/-- With floats, a file-scope `#pragma STDC FENV_ACCESS` (in any state)
is refused (`fenvPragmas`); without them it is not. -/
theorem fenv_pragma_floats_rejected :
    (idsOf (checkAt true { unit #[] with pragmas := #[{ text := "STDC FENV_ACCESS OFF", loc := at_ "t.c" }] }),
      idsOf (checkAt false { unit #[] with pragmas := #[{ text := "STDC FENV_ACCESS OFF", loc := at_ "t.c" }] })) =
      (["slice.fenv"], []) := by
  decide +kernel

/-- The pragma is recognised by its words, as the frontend reads them
(`Pragma.words`, and the vertical tab and form feed of C17 6.4p3): any white
space between them, and the second word whole. -/
theorem fenv_pragma_words :
    ["STDC\tFENV_ACCESS ON", "  STDC   FENV_ACCESS ON", "STDC FENV_ACCESS", "STDC FP_CONTRACT ON",
      "STDCFENV_ACCESS ON", "STDC FENV_ACCESSORY ON", "STDC\x0BFENV_ACCESS ON",
      "STDC\x0CFENV_ACCESS\x0CON"].map isFenvAccess =
      [true, true, true, false, false, false, true, true] := by
  decide +kernel

/-- Units with visibility attributes (`visibility_attrs`). -/
private def visSrcs : List String :=
  ["__attribute__((visibility(\"hidden\"))) int f(void) { return 0; }",
    "__attribute__((visibility(\"default\"))) int v = 1; int f(void) { return v; }",
    "__attribute__((visibility(\"hidden\"))) int v = 1; int f(void) { return v; }",
    "__attribute__((visibility(\"protected\"))) int f(void) { return 0; }",
    "__attribute__((visibility(\"internal\"))) int v = 1; int f(void) { return v; }",
    "__attribute__((visibility(\"hidden\"), weak)) int f(void) { return 0; }"]

/-- **Visibility attributes** (#245, `checkAttrs`): `default` and
`hidden` alone are in the slice; `protected` and `internal`, and a
visibility with another attribute, are not. -/
theorem visibility_attrs : True := by
  run_tac do
    let r := visSrcs.map ids?
    unless r == [some [], some [], some [], some ["slice.attribute"], some ["slice.attribute"],
        some ["slice.attribute"]] do
      throwError m!"got {repr r}"
  trivial

/-! Calls of variadic functions (issue #687): a call is typed at its own
signature, `callType` (the fixed parameters, then the promoted trailing
arguments' types), with at most `maxCallArgs` arguments of class INTEGER
and `maxSseArgs` of class SSE, counted apart, each trailing one of the
slice's integer or pointer types or, with the floats flag, `double`
(#868, `checkVaArgTy`). A variadic definition is in the slice since
varargs-defs PR 1a (`variadic_definition_accepted`, below). -/

/-- `int g(int, ...)`, the callee of the tests below. -/
private def vaTy : FunType := .mk intQ [intQ] true true
private def vaFn : Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "g" none)) intQ .lvalue (at_ "t.c")) false false []) intQ .rvalue (at_ "t.c")
private def lQ : QualType := .mk (.int .long) {} none
private def l0 : Expr := .mk (.intConst 0) lQ .rvalue (at_ "t.c")

/-- Nine arguments in all (three on the stack) are accepted, and 22 (six
in registers, sixteen on the stack); 23 are `slice.call`
(`Slice.maxCallArgs`). -/
theorem variadic_stack_args :
    (idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy #[i0, i0, l0, i0, i0, i0, i0, l0, i0]).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 22 i0)).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 23 i0)).rejections) =
    ([], [], ["slice.call"]) := by
  decide +kernel

/-- Six arguments in all are accepted, 23 are `slice.call`
(`variadic_stack_args`); a
trailing `double` is `slice.type` with floats off and accepted with
floats on (#868, `checkVaArgTy`; `variadic_float_trailing` for the
other floating types); a
trailing structure is `slice.type` (its type only is read); 23
through a non-variadic type are not `checkVaArgs`' to refuse. -/
theorem variadic_call_checked :
    (idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy #[i0, i0, l0, i0, i0, i0]).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 23 i0)).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy #[i0, d0]).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy #[i0, d0] true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy #[i0, .mk (.intConst 0) (.mk (.composite 0) {} none) .rvalue (at_ "t.c")]).rejections,
      idsOf (checkVaArgs #[] (at_ "t.c") "g" (.mk intQ [intQ] false true) (Array.replicate 23 i0)).rejections) =
    ([], ["slice.call"], ["slice.type"], [], ["slice.type"], []) := by
  decide +kernel

/-- With floats on, a trailing `float` (which the promotions never leave,
C17 6.5.2.2p7) and a trailing `long double` are `slice.type`
(`checkVaArgTy`: only `double` among the floating types, #868). -/
theorem variadic_float_trailing :
    (idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy #[i0, .mk (.intConst 0) (.mk (.float .float) {} none) .rvalue (at_ "t.c")]
        true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy #[i0, ld0] true).rejections) =
    (["slice.type"], ["slice.type"]) := by
  decide +kernel

/-- Six fixed parameters and six arguments (none trailing) are accepted,
and with sixteen more, trailing; a 23rd is `slice.call`. -/
theorem variadic_six_fixed :
    (idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [intQ, intQ, intQ, intQ, intQ, intQ] true true)
        #[i0, i0, i0, i0, i0, i0]).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [intQ, intQ, intQ, intQ, intQ, intQ] true true)
        (Array.replicate 22 i0)).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [intQ, intQ, intQ, intQ, intQ, intQ] true true)
        (Array.replicate 23 i0)).rejections) = ([], [], ["slice.call"]) := by
  decide +kernel

/-- With floats on, a floating *named* argument of a variadic call is not
`checkVaArgs`' to refuse (its type is `checkFunType`'s, at the flag);
since #868 a trailing `double` is not either, and the two count together
against the eight SSE ones: a named `double` and eight trailing ones are
`slice.call`. -/
theorem variadic_named_double :
    (idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [dblQ] true true) #[d0, i0] true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [dblQ] true true) #[d0, d0] true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [dblQ] true true) (Array.replicate 8 d0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [dblQ] true true) (Array.replicate 9 d0) true).rejections) =
    ([], [], [], ["slice.call"]) := by
  decide +kernel

/-- A variadic call's arguments are counted per register class (F16,
#692's S2b2b): 22 `int` arguments and a named `double` (23 in all) are
accepted, as are eight named `double`s and 22 `int`s; a ninth named
`double` is `slice.call`, and so is a 23rd `int` next to the `double`. -/
theorem variadic_per_class :
    (idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [dblQ] true true) (#[d0] ++ Array.replicate 22 i0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ (List.replicate 8 dblQ) true true)
        (Array.replicate 8 d0 ++ Array.replicate 22 i0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ (List.replicate 9 dblQ) true true)
        (Array.replicate 9 d0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn (.mk intQ [dblQ] true true) (#[d0] ++ Array.replicate 23 i0) true).rejections) =
    ([], [], ["slice.call"], ["slice.call"]) := by
  decide +kernel

-- A trailing `long double` counts as INTEGER (`Slice.sseTy` is `float` and
-- `double` only): 21 trailing `int`s after the fixed one and a `long double`
-- make 23, so the count's refusal and the type's both come.
#guard ((checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 22 i0 |>.push ld0) true).rejections.toList.map
      fun r => (r.id, decide ((r.message.splitOn "passes 23 arguments counted as of class INTEGER").length > 1))) ==
      [("slice.call", true), ("slice.type", false)]

/-- Both ceilings at once (#868): one fixed `int`, 21 trailing `int`s and
eight trailing `double`s (22 INTEGER, eight SSE) are accepted; a 23rd
INTEGER is `slice.call`, and so, apart, is a ninth SSE. -/
theorem variadic_joint_ceilings :
    (idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 22 i0 ++ Array.replicate 8 d0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 23 i0 ++ Array.replicate 8 d0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 22 i0 ++ Array.replicate 9 d0) true).rejections) =
    ([], ["slice.call"], ["slice.call"]) := by
  decide +kernel

/-- 23 `int` arguments and a trailing `long double` (floats on) get both
refusals, the INTEGER count's first, so neither hides the other. -/
theorem variadic_call_both_refusals :
    idsOf (checkCallee #[] (at_ "t.c") vaFn vaTy (Array.replicate 23 i0 |>.push ld0) true).rejections =
      ["slice.call", "slice.type"] := by
  decide +kernel

-- Eight named `double`s, 23 INTEGER arguments, a trailing `double` (the
-- ninth SSE one) and a trailing `long double` (floats on) get all three
-- refusals: the INTEGER count's, then the SSE count's (both `slice.call`,
-- told apart by their messages' classes), then the trailing type's.
#guard ((checkCallee #[] (at_ "t.c") vaFn (.mk intQ (List.replicate 8 dblQ) true true)
        (Array.replicate 8 d0 ++ Array.replicate 23 i0 |>.push d0 |>.push ld0) true).rejections.toList.map
      fun r => (r.id, decide ((r.message.splitOn "of class INTEGER").length > 1),
        decide ((r.message.splitOn "of class SSE").length > 1))) ==
      [("slice.call", true, false), ("slice.call", false, true), ("slice.type", false, false)]

/-- `callType` appends the trailing arguments' types and is not
variadic; a non-variadic type is its own (`Typed.callArity`'s tests are
`IR/Lc/LowerTests`' `typed_callArity`). -/
theorem variadic_callType :
    (callType vaTy #[i0, l0, i0] == .mk intQ [intQ, lQ, intQ] false true,
      callType (.mk intQ [intQ] false true) #[i0, l0] == .mk intQ [intQ] false true) = (true, true) := by
  decide +kernel

/-- `g`, the `_Noreturn` callee of `noreturn_checked`: a function designator of type `int (void)`, decayed to a pointer
to it (C17 6.3.2.1p4). -/
private def nrFn : Expr :=
  let fq : QualType := .mk (.function (.mk intQ [] false true)) {} none
  .mk (.conv .functionDecay (.mk (.var (.global "g" none)) fq .lvalue (at_ "t.c")) false false []) (.mk (.pointer fq) {} none)
    .rvalue (at_ "t.c")

/-- `_Noreturn` functions (C17 6.7.4p8): a `_Noreturn` definition `f`,
and a used `_Noreturn` declaration `g` that `f` calls, are not refused.
`checkNoreturn` refuses `main` declared `_Noreturn` (6.7.4p4), by its C
name (also with another symbol), with its message, and a `_Noreturn`
function with the symbol `main` under another C name, with its own. -/
theorem noreturn_checked :
    (idsOf (check (unit #[{ mkFn "g" "t.c" .external [] #[] ret0 with
          noreturn := true, body := none, definition := .none },
        { mkFn "f" "t.c" .external [] #[] (.block #[] #[.expr (.mk (.call nrFn #[] (.mk intQ [] false true) false) intQ .rvalue (at_ "t.c")),
          .ret (some (.mk (.intConst 0) intQ .rvalue (at_ "t.c")))]) with noreturn := true }])),
      ((check (unit #[{ mkFn "main" "t.c" .external [] #[] ret0 with noreturn := true }])).toList.map
        (·.message)),
      ((check (unit #[{ mkFn "main" "t.c" .external [] #[] ret0 with noreturn := true, symbol := "start" }])).toList.map
        (·.message)),
      ((check (unit #[{ mkFn "entry" "t.c" .external [] #[] ret0 with noreturn := true, symbol := "main" }])).toList.map
        (·.message))) =
    ([], ["the function 'main' is _Noreturn; C17 6.7.4p4 forbids a function specifier on main"],
      ["the function 'main' is _Noreturn; C17 6.7.4p4 forbids a function specifier on main"],
      ["the function 'entry' is _Noreturn and has the symbol 'main', outside the slice"]) := by
  decide +kernel

/-- `noreturn_checked`, continued: an unused `_Noreturn` declaration of
`main`; a `_Noreturn` function with another symbol (`slice.asm-shared`);
one whose symbol another C name of the unit shares, from either side (the
marked name an entry, or in `sharedFunctions`). -/
theorem noreturn_checked_names :
    (idsOf (check (unit #[{ mkFn "main" "t.c" .external [] #[] ret0 with
          noreturn := true, body := none, definition := .none }, mkFn "h" "t.c" .external [] #[] ret0])),
      ((check (unit #[{ mkFn "h" "t.c" .external [] #[] ret0 with noreturn := true, symbol := "h2" }])).toList.map
        (·.message)),
      idsOf (check { unit #[{ mkFn "h" "t.c" .external [] #[] ret0 with noreturn := true }] with
        sharedFunctions := #[{ mkFn "k" "t.c" .external [] #[] ret0 with
          symbol := "h", body := none, definition := .none }] }),
      ((check { unit #[mkFn "foo" "t.c" .external [] #[] ret0] with
        sharedFunctions := #[{ mkFn "main" "t.c" .external [] #[] ret0 with
          symbol := "foo", noreturn := true, body := none, definition := .none }] }).toList.map (·.message))) =
    (["slice.function"],
      ["the function 'h' is _Noreturn and its symbol 'h2' is not its C name or is shared with another C name (__asm__), outside the slice"],
      ["slice.asm-shared"],
      ["the function 'main' is _Noreturn; C17 6.7.4p4 forbids a function specifier on main"]) := by
  decide +kernel

/-- `noreturn_checked_names`, continued: a static `_Noreturn` helper with
another symbol (`static _Noreturn void h(void) __asm__("h2")`), and a
marked non-`main` declaration kept in `sharedFunctions` beside an
unmarked entry of its symbol, are `slice.asm-shared`. -/
theorem noreturn_checked_names_static_shared :
    (idsOf (check (unit #[{ mkFn "h" "t.c" .internal [] #[] ret0 with noreturn := true, symbol := "h2" }])),
      idsOf (check { unit #[mkFn "foo" "t.c" .external [] #[] ret0] with
        sharedFunctions := #[{ mkFn "k" "t.c" .external [] #[] ret0 with
          symbol := "foo", noreturn := true, body := none, definition := .none }] })) =
    (["slice.asm-shared"], ["slice.asm-shared"]) := by
  decide +kernel

/-- `int f(int n, ...) { return 0; }` is in the slice (varargs-defs PR
1a: `Slice.checkFunction` admits a variadic definition, and
`Slice.checkCovered` asks `C.DefCovered` of its named-parameter type,
`Slice.namedType`, which the declared type, variadic, fails), and a
declaration `int g(int, ...);` called as `g(0, 0L)` is not refused. -/
theorem variadic_definition_accepted :
    (idsOf (check (unit #[{ mkFn "f" "t.c" .external [intQ] #[] ret0 with type := vaTy }])),
      idsOf (check (unit #[{ mkFn "g" "t.c" .external [intQ] #[] ret0 with
          type := vaTy, body := none, definition := .none },
        mkFn "f" "t.c" .external [] #[] (.block #[] #[.ret (some (.mk (.call vaFn #[i0, l0] vaTy false) intQ .rvalue (at_ "t.c")))])]))) =
    ([], []) := by
  decide +kernel

/-! ### Function pointers (fn-ptr F3a; docs/design/SLICES.md, *Function pointers*) -/

private def fnTy (ps : List QualType) : FunType := .mk intQ ps false true
private def fnPtrQ (f : FunType) : QualType := .mk (.pointer (.mk (.function f) {} none)) {} none
private def fnPtrE (f : FunType) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "fp")) (fnPtrQ f) .lvalue (at_ "t.c")) false false []) (fnPtrQ f) .rvalue (at_ "t.c")

private def sPtrQ : QualType := .mk (.pointer (.mk (.composite 0) {} none)) {} none

/-- A pointer to a prototyped function of the slice's
parameters and result is a slice type (`Ty.fn`), also one taking or
returning a pointer to such a function (fn-ptr F3b-i) or a pointer to an
array of `int` or of such pointers (`Ty.arr`), and since fn-ptr F3b-ii
one taking a pointer to a structure, also nested, since fn-ptr F3d a
variadic one (its parameters ending in `TyList.va`), and since fn-ptr
F3e one without a prototype that lists no parameter types (`T (*)()`,
`Ty.fn` forgetting the prototype); one with a qualified parameter
(`Slice.plainQuals`: the frontend removes those, C17 6.7.6.3p15) is
not. -/
theorem fnptr_slice_types :
    QualType.slice? #[] (fnPtrQ (fnTy [intQ])) = some (.ptr (.fn (.int .int) (.cons (.int .int) .nil))) ∧
      QualType.slice? #[] (fnPtrQ (.mk intQ [intQ] true true)) = some (.ptr (.fn (.int .int) (.cons (.int .int) .va))) ∧
      QualType.slice? #[] (fnPtrQ (.mk intQ [] false false)) = some (.ptr (.fn (.int .int) .nil)) ∧
      QualType.slice? #[] (fnPtrQ (fnTy [fnPtrQ (fnTy [intQ])])) =
        some (.ptr (.fn (.int .int) (.cons (.ptr (.fn (.int .int) (.cons (.int .int) .nil))) .nil))) ∧
      QualType.slice? #[] (fnPtrQ (.mk (fnPtrQ (fnTy [])) [] false true)) =
        some (.ptr (.fn (.ptr (.fn (.int .int) .nil)) .nil)) ∧
      QualType.slice? #[] (fnPtrQ (fnTy [sPtrQ])) = some (.ptr (.fn (.int .int) (.cons (.ptr (.comp 0)) .nil))) ∧
      QualType.slice? #[] (fnPtrQ (fnTy [fnPtrQ (fnTy [sPtrQ])])) =
        some (.ptr (.fn (.int .int) (.cons (.ptr (.fn (.int .int) (.cons (.ptr (.comp 0)) .nil))) .nil))) ∧
      QualType.slice? #[] (fnPtrQ (fnTy [.mk (.int .int) { const := true } none])) = none ∧
      QualType.slice? #[] (fnPtrQ (fnTy [.mk (.pointer (.mk (.array intQ (.fixed 3)) {} none)) {} none])) =
        some (.ptr (.fn (.int .int) (.cons (.ptr (.arr (.int .int) 3)) .nil))) ∧
      QualType.slice? #[] (fnPtrQ (fnTy [.mk (.pointer (.mk (.array (fnPtrQ (fnTy [intQ])) (.fixed 3)) {} none)) {} none])) =
        some (.ptr (.fn (.int .int) (.cons (.ptr (.arr (.ptr (.fn (.int .int) (.cons (.int .int) .nil))) 3)) .nil))) := by
  decide +kernel

-- A floating scalar as the result (`double (*)(int)`) or a parameter
-- (`int (*)(double)`) is a part of a function type of the slice since
-- fn-ptr F3c (`Slice.sigPart?`, as `Ty.flt`; F3a's round 19 had refused
-- it); a call through one passes and returns its values only with the
-- floats flag (`checkCallee`). A qualified one is not a parameter of the
-- slice (`plainQuals`), as a qualified integer is not, and `long double`
-- is no part at all. The qualified entries are built directly: in a
-- declared function type a parameter's qualifier is not part of the type
-- (C17 6.7.6.3p15), so these check the representation only.
#guard QualType.slice? #[] (fnPtrQ (.mk dblQ [intQ] false true)) = some (.ptr (.fn (.flt .double) (.cons (.int .int) .nil)))
#guard QualType.slice? #[] (fnPtrQ (fnTy [dblQ])) = some (.ptr (.fn (.int .int) (.cons (.flt .double) .nil)))
#guard QualType.slice? #[] (fnPtrQ (.mk (.mk (.float .float) {} none) [.mk (.float .float) {} none] false true)) =
  some (.ptr (.fn (.flt .float) (.cons (.flt .float) .nil)))
#guard QualType.slice? #[] (fnPtrQ (.mk (.mk (.float .float) { const := true } none) [intQ] false true)) =
  some (.ptr (.fn (.flt .float) (.cons (.int .int) .nil)))
#guard (QualType.slice? #[] (fnPtrQ (fnTy [.mk (.float .double) { const := true } none]))).isNone
#guard (QualType.slice? #[] (fnPtrQ (fnTy [.mk (.float .longDouble) {} none]))).isNone
#guard (QualType.slice? #[] (fnPtrQ (.mk (.mk (.float .longDouble) {} none) [] false true))).isNone
#guard (QualType.slice? #[] (fnPtrQ (fnTy [.mk (.float .double) { volatile := true } none]))).isNone

-- The signature's reason names what `sliceParams?` and `fnRet?` refuse:
-- a qualified parameter, a qualified `void` result (`fnSigWhy`).
#guard ((fnSigWhy #[] 4 (fnTy [.mk (.int .int) { const := true } none])).splitOn "which is qualified").length > 1
#guard ((fnSigWhy #[] 4 (fnTy [.mk (.int .int) { const := true } none])).splitOn "though its function type").length == 1
#guard ((fnSigWhy #[] 4 (.mk (.mk .void { const := true } none) [] false true)).splitOn "a qualified 'void'").length > 1
#guard ((fnSigWhy #[] 4 (.mk (.mk .void {} none) [] false true)).splitOn "though its function type").length > 1
-- A `volatile` pointer before a fixed-length array of `int` is not
-- blamed on the element (`CType.arrHeld`: `int (*volatile *)[2]`), and a
-- `volatile` element is.
#guard ((fnSigWhy #[] 4 (fnTy [.mk (.pointer (.mk (.pointer (.mk (.array intQ (.fixed 2)) {} none)) { volatile := true } none)) {} none])).splitOn "whose element type").length == 1
#guard ((fnSigWhy #[] 4 (fnTy [.mk (.pointer (.mk (.array (.mk (.int .int) { volatile := true } none) (.fixed 2)) {} none)) {} none])).splitOn "whose element type").length > 1
-- An aligned array typedef (`typedef int A[2] __attribute__((aligned(32)))`)
-- is not blamed on its `int` element either, and the same array without
-- the alignment is in the slice.
#guard ((fnSigWhy #[] 4 (fnTy [.mk (.pointer (.mk (.array intQ (.fixed 2)) { align := 32 } none)) {} none])).splitOn "whose element type").length == 1
#guard (QualType.slice? #[] (fnPtrQ (fnTy [.mk (.pointer (.mk (.array intQ (.fixed 2)) {} none)) {} none]))).isSome

/-- An identity cast of a pointer to a function of the slice stays
refused (`Slice.identityPtrCast`, #808's, admits object pointers only),
as an identity cast of an object pointer is not. -/
theorem identity_cast_fn :
    (identityPtrCast #[] .cast (fnPtrQ (fnTy [intQ])) (fnPtrQ (fnTy [intQ])), identityPtrCast #[] .cast ipQ ipQ) =
      (false, true) := by
  decide +kernel

/-- A conversion between two pointers to functions of the slice is
admitted (C17 6.3.2.3p8, fn-ptr F3b-i, `ptrToPtrConv`); one between a
function pointer and `void *` is not, a refusal by type, whatever the
value (C17 defines it for a null pointer alone, 6.3.2.3p4; of any other
value it is no C17 conversion, 6.3.2.3p1, p8). -/
theorem fnptr_conv :
    ptrToPtrConv #[] (fnPtrQ (fnTy [intQ])) (fnPtrQ (fnTy [])) = true ∧
      ptrToPtrConv #[] (fnPtrQ (fnTy [intQ])) (.mk (.pointer (.mk .void {} none)) {} none) = false ∧
      ptrToPtrConv #[] (.mk (.pointer (.mk .void {} none)) {} none) (fnPtrQ (fnTy [intQ])) = false ∧
      ptrToPtrConv #[] (fnPtrQ (fnTy [intQ])) (.mk (.pointer (.mk (.int .int) {} none)) {} none) = false := by
  decide +kernel

/-- A function type taking and returning a function pointer is admitted
(`checkFunType`, fn-ptr F3b-i), and so, since fn-ptr F3b-ii, is one
taking a pointer to a function taking a pointer to a structure. -/
theorem fnptr_sig :
    (idsOf (checkFunType #[] (at_ "t.c") "f" (.mk (fnPtrQ (fnTy [intQ])) [fnPtrQ (fnTy [intQ])] false true)).rejections,
      idsOf (checkFunType #[] (at_ "t.c") "f" (.mk intQ [fnPtrQ (fnTy [sPtrQ])] false true)).rejections) =
    ([], []) := by
  decide +kernel

/-- A call through a function pointer of the slice is accepted, at most
`maxCallArgs` parameters: one with more is `slice.call`. -/
theorem fnptr_callee_checked :
    (idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy [intQ])) (fnTy [intQ]) #[i0]).rejections,
      idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy (List.replicate 22 intQ))) (fnTy (List.replicate 22 intQ))
        (Array.replicate 22 i0)).rejections,
      idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy (List.replicate 23 intQ))) (fnTy (List.replicate 23 intQ))
        (Array.replicate 23 i0)).rejections) = ([], [], ["slice.call"]) := by
  decide +kernel

/-- A call through a pointer to a function with floating parameters
(fn-ptr F3c) is accepted at the floats flag, at most `maxSseArgs` (8) of
them: one with 9 is `slice.call`; and without the flag its floating
parameter is refused (`checkFunType`). -/
theorem fnptr_callee_sse :
    (idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy (List.replicate 8 dblQ))) (fnTy (List.replicate 8 dblQ))
        (Array.replicate 8 i0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy (List.replicate 9 dblQ))) (fnTy (List.replicate 9 dblQ))
        (Array.replicate 9 i0) true).rejections,
      (idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy [dblQ])) (fnTy [dblQ]) #[i0]).rejections).isEmpty) =
      ([], ["slice.call"], false) := by
  decide +kernel

/-- A floating result alone (`float (*)(void)`) is accepted at the floats
flag and refused without it (`checkFunType`); the total stays at most
`maxCallArgs` (22) whatever the classes: 21 `int`s and a `double` pass,
22 and a `double` do not. -/
theorem fnptr_callee_sse_mixed :
    (idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (.mk fltQ' [] false true)) (.mk fltQ' [] false true) #[] true).rejections,
      (idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (.mk fltQ' [] false true)) (.mk fltQ' [] false true) #[]).rejections).contains
        "slice.type") = ([], true) ∧
    (idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy (List.replicate 21 intQ ++ [dblQ])))
        (fnTy (List.replicate 21 intQ ++ [dblQ])) (Array.replicate 22 i0) true).rejections,
      idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy (List.replicate 22 intQ ++ [dblQ])))
        (fnTy (List.replicate 22 intQ ++ [dblQ])) (Array.replicate 23 i0) true).rejections) = ([], ["slice.call"]) := by
  decide +kernel

/-- The two bounds of a call through a function pointer are checked
apart, each with its own diagnostic, over `float` and `double` alike:
14 `int`s and 8 SSE arguments (4 `double`, 4 `float`) pass; 5 `int`s
and 9 SSE (within the total) are refused once, for the SSE count; 15
`int`s and 8 SSE (23, within the SSE count) once, for the total; 14
`int`s and 9 SSE twice. -/
theorem fnptr_callee_sse_total :
    let ft (n k : Nat) := fnTy (List.replicate n intQ ++ List.replicate 4 dblQ ++ List.replicate k fltQ')
    let ids (n k : Nat) := idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (ft n k)) (ft n k) (Array.replicate (n + 4 + k) i0) true).rejections
    (ids 14 4, ids 5 5, ids 15 4, ids 14 5) = ([], ["slice.call"], ["slice.call"], ["slice.call", "slice.call"]) := by
  decide +kernel

private def vt : FunType := .mk intQ [intQ] true true
private def vids (ft : FunType) (as : Array Expr) (fl : Bool) : List String :=
  idsOf (checkCallee #[] (at_ "t.c") (fnPtrE ft) ft as fl).rejections

/-- A call through a pointer to a variadic function (fn-ptr F3d) has its
trailing arguments checked as a direct variadic call's (`checkVaArgs`,
for "a pointer to a variadic function"): six INTEGER arguments pass; 23
INTEGER are `slice.call`; a trailing `double` is `slice.type` without
the floats flag and passes with it. -/
theorem fnptr_callee_va :
    (vids vt #[i0, i0, l0, i0, i0, i0] false, vids vt (Array.replicate 23 i0) false, vids vt #[i0, d0] false,
      vids vt #[i0, d0] true) = ([], ["slice.call"], ["slice.type"], []) := by
  decide +kernel

/-- Through a pointer to a variadic function (fn-ptr F3d), nine SSE
arguments (one named `double`, eight trailing) are `slice.call`; a
trailing structure and a trailing `long double` are `slice.type`. The
named parameters keep the indirect call's own bound: 23 named are
`slice.call` there, and again as 23 INTEGER arguments of the call. -/
theorem fnptr_callee_va_more :
    (vids (.mk intQ [dblQ] true true) (Array.replicate 9 d0) true,
      vids vt #[i0, .mk (.intConst 0) (.mk (.composite 0) {} none) .rvalue (at_ "t.c")] false,
      vids vt #[i0, ld0] true, vids (.mk intQ (List.replicate 23 intQ) true true) (Array.replicate 23 i0) false) =
    (["slice.call"], ["slice.type"], ["slice.type"], ["slice.call", "slice.call"]) := by
  decide +kernel

/-- Through a pointer to a variadic function (fn-ptr F3d) the call's
bounds are per class: 22 INTEGER (one named, 21 trailing) and 8 SSE
arguments, 30 in all, pass. The indirect call's own total bounds the
named parameters, across classes: 22 named `int`s and a named `double`
are `slice.call`, the same `double` trailing passes. -/
theorem fnptr_callee_va_classes :
    (vids vt (#[i0] ++ Array.replicate 21 i0 ++ Array.replicate 8 d0) true,
      vids (.mk intQ (List.replicate 22 intQ ++ [dblQ]) true true) (Array.replicate 22 i0 ++ #[d0]) true,
      vids (.mk intQ (List.replicate 22 intQ) true true) (Array.replicate 22 i0 ++ #[d0]) true) =
    ([], ["slice.call"], []) := by
  decide +kernel

/-- `CType.vmSlice?` (the variably modified view) keeps the `, ...` as
`CType.slice?` does (fn-ptr F3d). -/
theorem fnptr_va_vm :
    CType.vmSlice? #[] (fnPtrQ (.mk intQ [intQ] true true)).ty =
        some (.ptr (.fn (.int .int) (.cons (.int .int) .va))) ∧
      CType.vmSlice? #[] (fnPtrQ (fnTy [intQ])).ty = some (.ptr (.fn (.int .int) (.cons (.int .int) .nil))) := by
  decide +kernel

/-- The message of a trailing-argument bound through a pointer names the
pointer, not a function. -/
theorem fnptr_callee_va_msg :
    ((checkCallee #[] (at_ "t.c") (fnPtrE (.mk intQ [intQ] true true)) (.mk intQ [intQ] true true)
        (Array.replicate 23 i0)).rejections.toList.map (·.message)) =
      ["a call of a pointer to a variadic function passes 23 arguments counted as of class INTEGER (every argument but a float or double); the slice passes at most 22"] := by
  decide +kernel

/-- A pointer to a variadic function type is a type of the slice distinct
from the non-variadic one with the same named parameters (C17
6.7.6.3p15: not compatible), its parameters ending in `TyList.va`
(`TyList.vaEnd`). -/
theorem fnptr_va_types :
    QualType.slice? #[] (fnPtrQ (.mk intQ [intQ, dblQ] true true)) =
        some (.ptr (.fn (.int .int) (.cons (.int .int) (.cons (.flt .double) .va)))) ∧
      QualType.slice? #[] (fnPtrQ (.mk intQ [intQ] true true)) ≠ QualType.slice? #[] (fnPtrQ (fnTy [intQ])) ∧
      QualType.slice? #[] (fnPtrQ (.mk (fnPtrQ (.mk intQ [intQ] true true)) [] false true)) =
        some (.ptr (.fn (.ptr (.fn (.int .int) (.cons (.int .int) .va))) .nil)) := by
  decide +kernel

/-- `float` and `double` are parts of a function type of the slice
(fn-ptr F3c, `sigPart?`), as `Ty.flt`, a result or an unqualified
parameter; a `const` parameter is not. -/
theorem fnptr_float_parts :
    (QualType.slice? #[] (fnPtrQ (.mk dblQ [intQ] false true)), QualType.slice? #[] (fnPtrQ (fnTy [dblQ])),
      QualType.slice? #[] (fnPtrQ (.mk fltQ' [fltQ'] false true)),
      (QualType.slice? #[] (fnPtrQ (fnTy [.mk (.float .double) { const := true } none]))).isNone,
      (QualType.slice? #[] (fnPtrQ (fnTy [.mk (.float .float) { const := true } none]))).isNone) =
      (some (.ptr (.fn (.flt .double) (.cons (.int .int) .nil))),
        some (.ptr (.fn (.int .int) (.cons (.flt .double) .nil))),
        some (.ptr (.fn (.flt .float) (.cons (.flt .float) .nil))), true, true) := by
  decide +kernel

/-- The bounds of a call through a function pointer with INTEGER
parameters only agree: `Bounds` (`Bounds.maxParams`: `Bounds.checkNode`
checks every call node's function type) and the slice's own
(`maxCallArgs`) are both 22 since #776 (six in registers, the rest on
the stack), so a seven-parameter call is admitted by both and a
23-parameter one refused by both. With SSE parameters they differ:
`Bounds` counts each class apart, the slice's total counts all (22
INTEGER and one SSE pass `Bounds` and not the slice,
`fnptr_callee_sse_mixed`). -/
theorem fnptr_call_bounds :
    (idsOf (checkCallee #[] (at_ "t.c") (fnPtrE (fnTy (List.replicate 7 intQ))) (fnTy (List.replicate 7 intQ))
        (Array.replicate 7 i0)).rejections,
      idsOf (VerifiedCC.Frontend.Bounds.checkNode (at_ "t.c")
        (.call (fnPtrE (fnTy (List.replicate 7 intQ))) (Array.replicate 7 i0) (fnTy (List.replicate 7 intQ)) false)),
      idsOf (VerifiedCC.Frontend.Bounds.checkNode (at_ "t.c")
        (.call (fnPtrE (fnTy (List.replicate 22 intQ))) (Array.replicate 22 i0) (fnTy (List.replicate 22 intQ)) false)),
      idsOf (VerifiedCC.Frontend.Bounds.checkNode (at_ "t.c")
        (.call (fnPtrE (fnTy (List.replicate 23 intQ))) (Array.replicate 23 i0) (fnTy (List.replicate 23 intQ)) false))) =
    ([], [], [], ["bounds.params"]) := by
  decide +kernel
-- fn-ptr F3b-i: `&f` (also in a static initialiser, and of a member),
-- `&*fp`, a function-pointer member, and a conversion between two
-- function pointer types; a structure with a member of a function
-- pointer type outside the slice is in the slice, as F3a has it, the
-- member's uses refused by type (below); one taking a pointer to a
-- structure is in the slice since fn-ptr F3b-ii.
#guard ids? "static int f(int x) { return x; } int (*p)(int) = &f;" == some []
#guard ids? "struct S { int (*f)(int); }; static int g(int x) { return x; } struct S s = { &g }; int h(void) { return s.f(1); }" == some []
#guard ids? "struct S { int (*f)(const char *, ...); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard ids? "struct T { int a; }; struct S { int (*f)(struct T *); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard ids? "int (*g(int (*f)(int)))(int) { return &*f; }" == some []
-- `&*` of a call, or of a comma or conditional whose value may be
-- one's, is refused whatever the pointer type (c17-162, #908): returning
-- a function pointer, an object pointer, or an object pointer holding a
-- function pointer (`F *`), called directly or through a function
-- pointer.
#guard ids? "typedef int (*F)(int); static F make(void) { return 0; } int h(void) { (void)&*make(); return 0; }" == some ["slice.expr"]
#guard ids? "typedef int (*F)(int); F g; static F make(void) { return g; } int h(int c) { (void)&*(c ? g : make()); (void)&*(0, make()); return 0; }" == some ["slice.expr", "slice.expr"]
#guard ids? "typedef int (*F)(int); F g; static F make(void) { return g; } int h(int c) { (void)&*(c ? g : g); (void)&*(make(), g); return 0; }" == some []
-- A GNU builtin's address on F3b-i's paths (`&`, a returned designator
-- and an argument): since #1096's pin the frontend refuses each use of a
-- builtin the unit redeclares (unsupported.builtin-redeclaration,
-- tests/intake/reject/fnptr-builtin-*.c).
#guard (ids? "void *__builtin_memcpy(void *, const void *, unsigned long); int __builtin_abs(int); typedef int (*A)(int); typedef void *(*M)(void *, const void *, unsigned long); static int apply(A f, int x) { return f(x); } M m(void) { return &__builtin_memcpy; } A r(void) { return __builtin_abs; } int h(void) { return apply(__builtin_abs, -1); }").isNone
-- `&*p` reads no object through `p` (C17 6.5.3.2p3), so it is no union
-- access beside a union member's write (`Expr.facts`); `*p == 0` and a
-- `*q` character load beside a store through a union pointer are the
-- controls (an `int` load beside a variable's member is admitted since
-- d72-unions U1, which needs a character access).
#guard ids? "typedef int (*F)(int); static int id(int x) { return x; } int h(void) { union { int n; unsigned u; } a = {0}; F p = id; return (a.n = 1) + (&*p == 0); }" == some []
#guard ids? "int h(void) { union { int n; unsigned u; } a = {0}; int x = 0; int *q = &x; return (a.n = 1) + (&*q == 0) + (&q[0] == 0); }" == some []
#guard ids? "int h(void) { union { int n; unsigned u; } a = {0}; int x = 0; int *q = &x; return (a.n = 1) + *q; }" == some []
#guard ids? "union A { int n; unsigned u; }; int h(union A *pa) { unsigned char x = 0; unsigned char *q = &x; return (pa->n = 1) + *q; }" == some ["slice.union-unseq"]
#guard ids? "static int *make(void) { return 0; } int h(void) { (void)&*make(); return 0; }" == some ["slice.expr"]
#guard ids? "typedef int (*F)(int); static F *make(void) { return 0; } int h(void) { (void)&*make(); return 0; }" == some ["slice.expr"]
#guard ids? "static int *make(void) { return 0; } int h(void) { (void)&*(&make)(); return 0; }" == some ["slice.expr"]
#guard ids? "static int *make(void) { return 0; } int h(int c) { int x; (void)&*(c ? &x : make()); return 0; }" == some ["slice.expr"]
#guard ids? "static int *make(void) { return 0; } int h(void) { int x; int *p = make(); (void)&*p; (void)&x; return 0; }" == some []
#guard ids? "int f(int); int (*g(void))(int) { return (int (*)(int))(long (*)(long))f; }" == some []

/-- `&f` is checked at the slice type of the pointer to the function's
type (C17 6.5.3.2p3): at another slice type, it is refused
(`Slice.checkNode`, fn-ptr F3b-i). `Slice.Ty` forgets pointee
qualifiers, so a C type differing only in them passes this check; the
frontend's typing (`WellTyped`) checks the elaborated C type. -/
theorem fnptr_addr_type :
    (idsOf (checkNode #[] (at_ "t.c") (fnPtrQ (fnTy [intQ])) false
        (.addrOf (.mk (.var (.global "f" none)) (.mk (.function (fnTy [intQ])) {} none) .lvalue (at_ "t.c")))).rejections,
      idsOf (checkNode #[] (at_ "t.c") (fnPtrQ (fnTy [])) false
        (.addrOf (.mk (.var (.global "f" none)) (.mk (.function (fnTy [intQ])) {} none) .lvalue (at_ "t.c")))).rejections) =
    ([], ["slice.expr"]) := by
  decide +kernel

/-- Whether some message of `check` contains `pat`, or `none` if
elaboration failed. -/
private def anyMsg? (src pat : String) : Option Bool :=
  (elab? src).map fun p => (check p).toList.any fun r => (r.message.splitOn pat).length > 1

-- A volatile pointer to a function of the slice as a member is refused
-- for its volatile qualifier (`memberOk`); a pointer to an array of
-- unknown length of them is a member type outside the slice's object
-- types, in the slice while it is not used.
#guard ids? "struct S { int (*volatile f)(int); int n; }; int h(struct S *s) { return s->n; }" == some ["slice.member"]
#guard ids? "struct S { int (*(*row)[])(int); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard ids? "struct S { int (*(*row)[2])(int); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard anyMsg? "int (*volatile p)(int); int h(void) { return 0; }" "a pointer to a function type:" == some false
#guard anyMsg? "int (*volatile p)(int); int h(void) { return 0; }" "'volatile pointer to a function type'" == some true
#guard ids? "int (*volatile p)(int); int h(void) { return 0; }" == some ["slice.volatile"]
-- A pointer to a variadic function is in the slice since fn-ptr F3d.
#guard ids? "int (*p)(int, ...); int h(void) { return 0; }" == some []
#guard ids? "struct S { int (*f)(int, long double); const int n; }; int h(struct S *s) { return s->n; }" == some ["slice.member"]
#guard ids? "struct S { int (*f)(int, long double); int n; }; int h(struct S *s) { return s->n; }" == some []
-- A conversion between two function pointer types one of which is outside
-- the slice is defined by C17 (6.3.2.3p8): its message says so, not "no
-- C17 conversion".
#guard anyMsg? "int f(int, long double); int (*g(void))(int) { return (int (*)(int))f; }"
  "between two pointers to function types, one of them a function type outside the slice" == some true
#guard anyMsg? "int f(int, long double); int (*g(void))(int) { return (int (*)(int))f; }" "no C17 conversion" == some false
-- Members of function pointer types outside the slice, of either kind,
-- beside one of a two-dimensional array of them of the slice (`Ty.arr`).
#guard ids? "struct S { int (*v)(int, long double); int (*(*u)[])(int); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard ids? "struct S { int (*v)(int, long double); int (*u[2][2])(int); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard ids? "struct S { int (*u[2][2])(int); int n; }; int h(struct S *s) { return s->u[1][0](s->n); }" == some []
-- The address of a function-pointer member, and a call through it.
#guard ids? "typedef int (*F)(int); struct S { F f; }; int g(int x) { return x; } int h(void) { struct S s = {0}; s.f = g; F *p = &s.f; return (*p)(1); }" == some []
-- The null pointer constant compared with a function pointer or cast to
-- one is admitted (the pinned frontend, since #887, converts it by
-- `nullToPointer`, C17 6.3.2.3p3); an ordinary conversion between a
-- function pointer and 'void *' is no C17 conversion.
#guard ids? "typedef int (*F)(int); F p; int h(void) { return p == (void *)0; }" == some []
#guard ids? "typedef int (*F)(int); int h(void) { F q = (F)(void *)0; return q != 0; }" == some []
#guard ids? "typedef int (*F)(int); F p; int h(void) { return (void *)0 == p; }" == some []
#guard anyMsg? "typedef int (*F)(int); void *out(F f) { return (void *)f; }" "no C17 conversion" == some true
#guard anyMsg? "typedef int (*F)(int); F in(void *p) { return (F)p; }" "no C17 conversion" == some true
-- A null pointer constant is an integer constant expression of value 0,
-- optionally cast to `void *` (C17 6.3.2.3p3: `0`, `(void *)0`,
-- `(void *)(1 - 1)`); a conversion of an already formed pointer, a null
-- one of another type or through a further conversion, is not one.
#guard anyMsg? "typedef int (*F)(int); int h(void) { F q = (F)(int *)0; return q != 0; }" "no C17 conversion" == some true
#guard anyMsg? "typedef int (*F)(int); int h(void) { F q = (F)(const void *)0; return q != 0; }" "no C17 conversion" == some true
#guard anyMsg? "typedef int (*F)(int); int h(void) { F q = (F)(void *)(int *)0; return q != 0; }" "no C17 conversion" == some true
-- A nested signature's message names its leaf reason (`Slice.fnSigWhy`).
-- Since fn-ptr F3b-ii, a pointer to a structure in a nested signature is
-- in the slice.
#guard ids? "struct S; int (*p)(int (*)(struct S *)); int h(void) { return 0; }" == some []
#guard ids? "struct S; int (*(*p)(void))(struct S *); int h(void) { return 0; }" == some []
-- A structure holding by value one with a member of a function pointer
-- type outside the slice: its objects, other members' accesses and
-- pointer arithmetic are in the slice.
#guard ids? "struct I { int (*p)(); }; struct O { struct I i; int n; }; struct O o; int h(struct O *q) { return q->n + ((q + 1) == q) + o.n; }" == some []
-- A member access holding a function pointer in a unit with no object of
-- the structure type (the object can come from another unit), and a
-- `const` function-pointer member, refused by `memberOk`'s other rules.
#guard ids? "typedef int (*F)(int); struct S { F handlers[2]; }; int run(struct S *q) { return q->handlers[1](1); }" == some []
#guard ids? "typedef int (*F)(int); struct S { const F cb; int n; }; int run(struct S *q) { return q->n; }" == some ["slice.member"]
-- A qualified function type (C17 6.7.3p9) is named as such through a
-- conversion's endpoint and a structure's member (`Slice.fnHeldWhy`).
#guard anyMsg? "typedef int FT(int); typedef int (*F)(int); void h(F f) { (void)(const FT *)f; }"
  "(the target type: it points to a qualified function type" == some true
#guard ids? "typedef int FT(int); struct S { const FT *p; int n; }; int h(struct S *s) { return s->n; }" == some []
#guard anyMsg? "typedef int FT(int); struct S { const FT *p; int n; }; int h(struct S *s) { return s->p == 0; }"
  "it points to a qualified function type" == some true
-- Nested in a signature, a qualified function type keeps its reason; with
-- a `long double` parameter too, both are named (`Slice.fnQualWhy`).
#guard anyMsg? "typedef int FT(int); int (*p)(const FT *); int h(void) { return 0; }"
  "which holds a pointer to a function type outside the slice, where it points to a qualified function type" == some true
#guard anyMsg? "typedef int FT(int, long double); const FT *p; int h(void) { return 0; }"
  "it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined); and its parameter 2 has type 'long double'" == some true
-- A conversion between two function pointer types, one outside the slice,
-- names that endpoint's reason; one without a prototype is in the slice
-- since fn-ptr F3e, either way (C17 6.3.2.3p8).
#guard anyMsg? "typedef int (*F)(int); typedef int (*V)(int, long double); void h(F f) { (void)(V)f; }"
  "one of them a function type outside the slice (the target type: its parameter 2 has type 'long double'" == some true
#guard anyMsg? "typedef int (*F)(int); typedef int (*V)(int, long double); F h(V u) { return (F)u; }"
  "(the source type: its parameter 2 has type 'long double'" == some true
#guard ids? "typedef int (*F)(int); typedef int (*U)(); void h(F f) { (void)(U)f; }" == some []
#guard ids? "typedef int (*F)(int); typedef int (*U)(); F h(U u) { return (F)u; }" == some []
-- A pointer to an array of function pointers as a member is in the slice
-- (`Ty.arr`), and an array of them is said to hold one.
#guard ids? "struct S { int (*(*p)[2])(int); int n; }; int h(struct S *s) { return (s + 1) == s; }" == some []
#guard ids? "struct S { int (*p[2])(int, long double); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard anyMsg? "struct S { int (*p[2])(int, long double); int n; }; int h(struct S *s) { (void)&s->p; return s->n; }"
  "'&' has type 'pointer to array of pointer to a function type', which holds a pointer to a function type: its parameter 2 has type 'long double'" == some true
#guard ids? "int (*p)(int (*)()); int h(void) { return 0; }" == some []
#guard anyMsg? "int (*p)(int (*)(long double)); int h(void) { return 0; }" "has type 'long double'" == some true
#guard ids? "int (*p)(int (*)(float)); int h(void) { return 0; }" == some []
-- Every parameter outside the slice is named, in either order.
#guard anyMsg? "int (*p)(int (*)(long double), long double); int h(void) { return 0; }"
  "which holds a pointer to a function type outside the slice, where its parameter 1 has type 'long double'" == some true
#guard anyMsg? "int (*p)(int (*)(long double), long double); int h(void) { return 0; }" "its parameter 2 has type 'long double'" == some true
#guard anyMsg? "int (*p)(long double, int (*)(long double)); int h(void) { return 0; }" "its parameter 1 has type 'long double'" == some true
#guard anyMsg? "int (*p)(long double, int (*)(long double)); int h(void) { return 0; }"
  "which holds a pointer to a function type outside the slice, where its parameter 1 has type 'long double'" == some true
-- A structure with a member of an unprototyped function pointer type is
-- in the slice, and since fn-ptr F3e so is a use of the member.
#guard ids? "struct S { int (*f)(); int n; }; int h(struct S *s) { return s->n; }" == some []
#guard ids? "struct S { int (*f)(); int n; }; struct S s;" == some []
#guard ids? "struct S { int (*f)(); int n; }; int h(struct S *s) { return s->f == 0; }" == some []
-- Each use of a member of a function pointer type outside the slice (a
-- pointer to a function with a `long double` parameter) is refused by type, at the node using
-- it (C17 6.7.2.1; F3b-i's settled item 21): a read (the lvalue
-- conversion), a call (the called pointer), an assignment, `&s->f`, an
-- automatic initialiser and both static initialisers (the function
-- decay); the structure itself, assigned whole and used by pointer, is in
-- the slice. (The `long double` argument's conversion in the call and
-- `vinc`'s parameter, where its declaration is used, are refused too.)
#guard ids? "typedef int (*V)(int, long double); struct S { V f; int n; }; int h(struct S *s) { (void)s->f; return s->n; }" == some ["slice.type"]
#guard anyMsg? "typedef int (*V)(int, long double); struct S { V f; int n; }; int h(struct S *s) { (void)s->f; return s->n; }"
  "the lvalue conversion has type 'pointer to a function type', a pointer to a function type: its parameter 2 has type 'long double'" == some true
#guard ids? "typedef int (*V)(int, long double); struct S { V f; int n; }; int h(struct S *s) { return s->f(1, 2); }" == some ["slice.type", "slice.type", "slice.type"]
#guard anyMsg? "typedef int (*V)(int, long double); struct S { V f; int n; }; int h(struct S *s) { return s->f(1, 2); }"
  "the called pointer has type 'pointer to a function type', a pointer to a function type: its parameter 2 has type 'long double'" == some true
#guard ids? "typedef int (*V)(int, long double); struct S { V f; int n; }; void h(struct S *s) { s->f = 0; }" == some ["slice.type"]
#guard anyMsg? "typedef int (*V)(int, long double); struct S { V f; int n; }; void h(struct S *s) { s->f = 0; }"
  "an assignment has type 'pointer to a function type', a pointer to a function type: its parameter 2 has type 'long double'" == some true
#guard anyMsg? "typedef int (*V)(int, long double); struct S { V f; int n; }; int h(struct S *s) { return &s->f == 0; }"
  "'&' has type 'pointer to pointer to a function type', which holds a pointer to a function type: its parameter 2 has type 'long double'" == some true
#guard ids? "typedef int (*V)(int, long double); int vinc(int, long double); struct S { V f; int n; }; int h(void) { struct S s = { vinc, 1 }; return s.n; }" == some ["slice.type", "slice.init"]
#guard anyMsg? "typedef int (*V)(int, long double); int vinc(int, long double); struct S { V f; int n; }; int h(void) { struct S s = { vinc, 1 }; return s.n; }"
  "the function-to-pointer decay has type 'pointer to a function type', a pointer to a function type: its parameter 2 has type 'long double'" == some true
#guard ids? "typedef int (*V)(int, long double); int vinc(int, long double); struct S { V f; int n; }; struct S g = { vinc, 1 }; int h(void) { return g.n; }" == some ["slice.type", "slice.type"]
#guard anyMsg? "typedef int (*V)(int, long double); int vinc(int, long double); struct S { V f; int n; }; struct S g = { vinc, 1 }; int h(void) { return g.n; }"
  "the function-to-pointer decay has type 'pointer to a function type', a pointer to a function type: its parameter 2 has type 'long double'" == some true
#guard ids? "typedef int (*V)(int, long double); int vinc(int, long double); struct S { V f[2]; int n; }; struct S g = { { vinc, vinc }, 1 }; int h(void) { return g.n; }" == some ["slice.type", "slice.type", "slice.type"]
#guard ids? "typedef int (*V)(int, long double); struct S { V f; int n; }; struct S g; int h(struct S *s) { *s = g; return s->n + (s + 1 == s); }" == some []

/-! ### Twins (fn-ptr F3b-ii, `slice.fnptr-twin`, decision 72)

Two entries of a unit's table that another unit's single type may be
compatible with (`Slice.compTwin`), and the refusal of the types holding
a function type that names one (`Slice.checkTwins`). -/

private def tComp (tag : Option String) (ms : List (String × Nat)) (sz : Nat) (u : Bool := false) : Composite :=
  { tag, isUnion := u, members := (ms.map fun (n, o) => ({ name := some n, type := intQ, offset := o } : Member)).toArray,
    size := sz, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `tComp none [("a", 0)] 4` with `a` a bit-field of width 3. -/
private def tCompBits : Composite :=
  let bf : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, signed := true }
  let m : Member := { name := some "a", type := intQ, offset := 0, bitField := some bf }
  { tComp none [("a", 0)] 4 with members := #[m] }

/-- An untagged entry of one bit-field `a` of width `w`, its storage unit
at `uo` of size `us`, at bit `bp`, and an entry of size `sz`. -/
private def tCompBitsAt (w uo us bp sz : Nat) : Composite :=
  let bf : BitFieldLayout := { unitOffset := uo, unitSize := us, bitPos := bp, width := w, signed := true }
  let m : Member := { name := some "a", type := intQ, offset := uo, bitField := some bf }
  { tComp none [("a", 0)] sz with members := #[m] }

/-- Twins (`compTwin`): one tag and kind whatever the members; untagged
of the same member names and bit-field widths, member types aside (an `ldiv_t`- and
`lldiv_t`-shaped pair), sizes aside (a flexible array member against
`char d[8]`) and offsets aside (a packed layout, #1404), not of other
names; structures in declaration order, unions as a multiset. -/
theorem fnptr_twin_comp :
    (compTwin (tComp (some "S") [("a", 0)] 4) (tComp (some "S") [("b", 0), ("c", 4)] 8),
      compTwin (tComp (some "S") [("a", 0)] 4) (tComp (some "S") [("a", 0)] 4 true),
      compTwin (tComp none [("quot", 0), ("rem", 8)] 16) (tComp none [("quot", 0), ("rem", 8)] 16),
      compTwin (tComp none [("a", 0)] 4) (tComp none [("b", 0)] 4),
      compTwin (tComp none [("a", 0), ("b", 4)] 8) (tComp none [("b", 0), ("a", 4)] 8),
      compTwin (tComp none [("a", 0), ("b", 0)] 4 true) (tComp none [("b", 0), ("a", 0)] 4 true),
      compTwin (tComp none [("n", 0), ("d", 4)] 4) (tComp none [("n", 0), ("d", 4)] 12)) =
      (true, false, true, false, false, true, true) := by
  decide +kernel

/-- Untagged twins without offsets (#1404): `{ char c; int i; }` and its
`__attribute__((packed))` copy, `i` at offsets 4 and 1, are twins; other
names still are not. -/
theorem fnptr_twin_offsets :
    (compTwin (tComp none [("c", 0), ("i", 4)] 8) (tComp none [("c", 0), ("i", 1)] 5),
      compTwin (tComp none [("c", 0), ("i", 4)] 8) (tComp none [("c", 0), ("j", 1)] 5)) =
      (true, false) := by
  decide +kernel

private def twinUnit (cs : Array Composite) : Program :=
  { unitG #[mkGlob "g" (fnPtrQ (fnTy [sPtrQ]))] #[] with composites := cs }

/-- The twin refusal of a unit (`checkTwins`): a global of a function
pointer type naming entry 0, refused when entry 1 is its twin, not
otherwise; a global of the object pointer type `struct S *` is not
refused (only entries a function type names count). -/
theorem fnptr_twin_site :
    (idsOf (checkTwins (twinUnit #[tComp (some "S") [("a", 0)] 4, tComp (some "S") [("b", 0)] 4]) (fun _ => false)).rejections,
      idsOf (checkTwins (twinUnit #[tComp (some "S") [("a", 0)] 4, tComp (some "T") [("a", 0)] 4]) (fun _ => false)).rejections,
      idsOf (checkTwins { unitG #[mkGlob "g" sPtrQ] #[] with
        composites := #[tComp (some "S") [("a", 0)] 4, tComp (some "S") [("b", 0)] 4] } (fun _ => false)).rejections) =
      (["slice.fnptr-twin"], [], []) := by
  decide +kernel

/-- A call through a local function pointer whose type names entry 0. -/
private def twinCall : Expr :=
  .mk (.call (.mk (.var (.local "p")) (fnPtrQ (fnTy [sPtrQ])) .rvalue (at_ "t.c")) #[] (fnTy [sPtrQ]) false)
    intQ .rvalue (at_ "t.c")

/-- The twin walk of an expression and of a statement (`Expr.twin?`,
`twinStmt`): an indirect call's callee is walked (its type names entry
0); with entry 0 not twinned, nothing is found. -/
theorem fnptr_twin_expr :
    ((Expr.twin? (fun c => c == 0) (fun _ => false) twinCall).isSome, (twinStmt (fun c => c == 0) (fun _ => false) (.expr twinCall)).size,
      (Expr.twin? (fun c => c == 1) (fun _ => false) twinCall).isSome) = (true, 1, false) := by
  decide +kernel

/-- The twin walk of the VLA statements, as `d72Stmt`'s (#1383): a
bound's and an allocation's size, and the jump a `vlaExit` wraps (a
returned value). The intake refuses these statements (`slice.vla`), so
only the walk itself can show them. -/
theorem fnptr_twin_vla :
    ((twinStmt (fun c => c == 0) (fun _ => false) (.vlaBound "n" twinCall)).size,
      (twinStmt (fun c => c == 0) (fun _ => false) (.vlaAlloc "a" twinCall 8)).size,
      (twinStmt (fun c => c == 0) (fun _ => false) (.vlaExit #["a"] (.ret (some twinCall)))).size) = (1, 1, 1) := by
  decide +kernel

-- One tag and kind: twins whatever the members (a third unit's
-- incomplete entry is compatible with both); a structure and a union of
-- one tag are not.
#guard compTwin (tComp (some "S") [("a", 0)] 4) (tComp (some "S") [("b", 0), ("c", 4)] 8)
#guard !compTwin (tComp (some "S") [("a", 0)] 4) (tComp (some "S") [("a", 0)] 4 true)
#guard !compTwin (tComp (some "S") [("a", 0)] 4) (tComp (some "T") [("a", 0)] 4)
-- Untagged: the same member names and bit-field widths; the member types are not
-- compared, so `ldiv_t`- and `lldiv_t`-shaped entries are twins; nor are
-- offsets (since #1404: GNU layout attributes change them between
-- compatible types), so a packed layout is a twin; other names or
-- another order are not; a union's members in any order.
#guard compTwin (tComp none [("a", 0)] 4) (tComp none [("a", 0)] 4)
#guard compTwin (tComp none [("c", 0), ("i", 4)] 8) (tComp none [("c", 0), ("i", 1)] 5)
#guard !compTwin (tComp none [("a", 0)] 4) (tComp none [("b", 0)] 4)
#guard !compTwin (tComp none [("a", 0), ("b", 4)] 8) (tComp none [("b", 0), ("a", 4)] 8)
#guard compTwin (tComp none [("a", 0), ("b", 0)] 4 true) (tComp none [("b", 0), ("a", 0)] 4 true)
#guard !compTwin (tComp none [("a", 0)] 4) (tComp (some "A") [("a", 0)] 4)
#guard !compTwin (tComp none [("a", 0)] 4) (tComp none [("a", 0)] 4 true)
-- Unions of as many members, of other names: not twins.
#guard !compTwin (tComp none [("a", 0), ("b", 0)] 4 true) (tComp none [("a", 0), ("c", 0)] 4 true)
-- Each checked key alone: one name and order; one member, one a
-- bit-field (of width 3); and what is not compared: the offset (since
-- #1404), the size (`struct { int n; char d[]; }` against `char d[8]`,
-- compatible in C17 though `C.CompMatch` asks for one size) and the
-- alignment.
#guard compTwin (tComp none [("a", 0), ("b", 4)] 8) (tComp none [("a", 0), ("b", 8)] 12)
#guard !compTwin (tComp none [("a", 0)] 4) tCompBits
-- Two bit-fields: of widths 3 and 4 at one place, no twins; of one
-- width in other storage units (a packed or aligned layout), twins.
#guard !compTwin (tCompBitsAt 3 0 4 0 4) (tCompBitsAt 4 0 4 0 4)
#guard compTwin (tCompBitsAt 3 0 4 0 4) (tCompBitsAt 3 0 1 0 1)
#guard compTwin (tCompBitsAt 3 0 4 0 4) (tCompBitsAt 3 8 8 5 16)
#guard compTwin (tComp none [("n", 0), ("d", 4)] 4) (tComp none [("n", 0), ("d", 4)] 12)
#guard compTwin (tComp none [("a", 0)] 4) { tComp none [("a", 0)] 4 with align := 8 }
#guard ids? "typedef struct { long quot; long rem; } L; typedef struct { long long quot; long long rem; } LL; int (*p)(L *); int h(void) { return 0; }" == some ["slice.fnptr-twin"]
-- A cast to a function type naming a block-scope twin (fncast-blockstruct.c),
-- with other members too.
#guard ids? "struct S { int a; }; void f(struct S *); void g(void) { struct S { long b; } t = {0}; ((void (*)(struct S *))f)(&t); }" == some ["slice.fnptr-twin"]
-- The same call in a GNU statement expression at statement position, of
-- type `void` with no result expression (`Stmt.voidStmtExpr?`
-- recognizes it, bare, cast to `void` or in glibc's `assert` shape, and
-- `checkStmt` checks its body), nested too, and a control without the
-- call: the twin
-- walk goes through its body's statements (`Slice.twinStmt`, #1383).
#guard ids? "struct S { int a; }; void f(struct S *); void g(void) { struct S { long b; } t = {0}; ({ if (1) ((void (*)(struct S *))f)(&t); }); }" == some ["slice.fnptr-twin"]
#guard ids? "struct S { int a; }; void f(struct S *); void g(void) { struct S { long b; } t = {0}; ({ if (1) ({ if (1) ((void (*)(struct S *))f)(&t); }); }); }" == some ["slice.fnptr-twin"]
#guard ids? "struct S { int a; }; void f(struct S *); void g(void) { struct S { long b; } t = {0}; (void)({ if (1) ((void (*)(struct S *))f)(&t); }); }" == some ["slice.fnptr-twin"]
#guard ids? "struct S { int a; }; void f(struct S *); void g(void) { struct S { long b; } t = {0}; ((void)sizeof(int), ({ if (1) ((void (*)(struct S *))f)(&t); })); }" == some ["slice.fnptr-twin"]
#guard ids? "struct S { int a; }; void f(struct S *); void g(void) { struct S { long b; } t = {0}; ({ if (1) (void)t.b; }); }" == some []
-- A call through a pointer to a function type without a prototype
-- (fn-ptr F3e, `callTwin?`) passing a block-scope twin: its type names
-- no entry, the arguments' types do; with no twin, admitted.
#guard ids? "struct S { int a; }; void (*getp(void))(); void g(void) { struct S { long b; } t = {0}; void (*p)() = getp(); p(&t); }" == some ["slice.fnptr-twin"]
#guard anyMsg? "struct S { int a; }; void (*getp(void))(); void g(void) { struct S { long b; } t = {0}; void (*p)() = getp(); p(&t); }"
  "the function type that a call through a pointer to a function type without a prototype is checked at, from its arguments' types" == some true
#guard ids? "struct S { int a; }; void (*getp(void))(); void g(void) { struct S t = {0}; void (*p)() = getp(); p(&t); }" == some []
-- Untagged twins: the converted pointer's type, an object's type.
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; int get(A *p); int use(B *b) { return ((int (*)(B *))get)(b); }" == some ["slice.fnptr-twin"]
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; int get(A *p); int use(B *b) { int (*g)(B *) = 0; (void)g; return 0; }" == some ["slice.fnptr-twin", "slice.fnptr-twin", "slice.fnptr-twin"]
-- A parameter of a declared, used function and a result.
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; void reg(void (*cb)(A *)); int use(B *b) { reg(0); return 0; }" == some ["slice.fnptr-twin", "slice.fnptr-twin"]
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; int (*pick(void))(A *); int use(B *b) { return pick() == 0; }" == some ["slice.fnptr-twin", "slice.fnptr-twin"]
-- Found behind a nested signature, a nested result and an array in a
-- signature, the only route to the entry in each; with untagged entries
-- of other member names, not.
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; void (*p)(void (*)(A *)); int h(B *b) { return b != 0; }" == some ["slice.fnptr-twin"]
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; int (*(*p)(void))(A *); int h(B *b) { return b != 0; }" == some ["slice.fnptr-twin"]
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; void (*p)(A *(*)[2]); int h(B *b) { return b != 0; }" == some ["slice.fnptr-twin"]
#guard ids? "typedef struct { int a; } A; typedef struct { int b; } B; void (*p)(void (*)(A *)); int h(B *b) { return b != 0; }" == some []
#guard ids? "typedef struct { int a; } A; typedef struct { int b; } B; int (*(*p)(void))(A *); int h(B *b) { return b != 0; }" == some []
#guard ids? "typedef struct { int a; } A; typedef struct { int b; } B; void (*p)(A *(*)[2]); int h(B *b) { return b != 0; }" == some []
-- A static initialiser's and a variadic argument's expressions are sites;
-- with untagged entries of other member names, not refused.
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; int get(A *p); static int (*gp)(void) = (int (*)(void))get; int h(B *b) { return gp == 0; }" == some ["slice.fnptr-twin"]
#guard ids? "typedef struct { int a; } A; typedef struct { int b; } B; int get(A *p); static int (*gp)(void) = (int (*)(void))get; int h(B *b) { return gp == 0; }" == some []
#guard ids? "typedef struct { int a; } A; typedef struct { int a; } B; int get(A *p); int sink(int, ...); int h(void) { return sink(1, (int (*)(B *))get); }" == some ["slice.fnptr-twin"]
#guard ids? "typedef struct { int a; } A; typedef struct { int b; } B; int get(A *p); int sink(int, ...); int h(void) { return sink(1, (int (*)(B *))get); }" == some []
-- A flexible array member against an array of fixed length: twins.
#guard ids? "typedef struct { int n; char d[]; } A; typedef struct { int n; char d[8]; } B; int (*p)(A *); int h(B *b) { return b != 0; }" == some ["slice.fnptr-twin"]
-- A call through a member of an untwinned structure whose member type
-- names a twin is refused at the member expression; the structure's
-- declaration alone is not.
#guard ids? "struct T { int a; }; struct W { void (*m)(struct T *); }; void use(struct W *w, struct T *t) { w->m(t); } void o(void) { struct T { long b; } u = {0}; (void)u.b; }" == some ["slice.fnptr-twin"]
#guard ids? "struct T { int a; }; struct W { void (*m)(struct T *); }; int use(struct W *w) { return w != 0; } void o(void) { struct T { long b; } u = {0}; (void)u.b; }" == some []
-- Not refused: twins no function type names; a direct call of a function
-- taking a twinned entry's pointer; untagged entries of other names; a
-- structure and a union of one tag.
#guard ids? "struct S { int a; }; void f(struct S *); void g(void) { struct S { int a; } t = {0}; (void)t.a; } void h(struct S *s) { f(s); }" == some []
#guard ids? "typedef struct { int a; } A; typedef struct { int b; } B; int get(A *p); int use(B *b) { int (*g)(A *) = get; (void)b; return g == 0; }" == some []
#guard ids? "struct S { int a; }; int get(struct S *p); void g(void) { union S { int a; } u = {0}; (void)u.a; } int use(void) { int (*f)(struct S *) = get; return f == 0; }" == some []

-- A type holding a pointer to a function of the slice, refused for
-- another reason, says its function type is the slice's.
#guard anyMsg? "int (*(*p)[])(int); int h(void) { return 0; }" "though its function type is the slice's" == some true
#guard ids? "int (*p[2][2])(int); int h(void) { return p[1][0](1); }" == some []
-- A volatile pointer to a function is no volatile object of the slice (c-2c).
#guard anyMsg? "int (*volatile p)(int); int h(void) { return 0; }" "outside the slice's volatile objects" == some true

/-- The messages of `check`, or `none` if elaboration failed. -/
private def msgs? (src : String) : Option (List String) :=
  (elab? src).map fun p => (check p).toList.map (·.message)

private def holds (m s : String) : Bool := (m.splitOn s).length > 1

/-! The messages of fn-ptr F3a's refusals name the unblocker that lifts
them (scripts/tracker/unblockers.toml routes by them): a conversion
between a pointer to a function and one to an object or `void`, and a
`__builtin_memcpy` operand so converted, give J.5.7's extension and not
F3b. `(void *)0` against a function pointer, or cast to one, is in since
the lean-c-frontend pin of #887, which converts it as a null pointer
constant (`nullToPointer`, C17 6.3.2.3p3). -/
#guard (msgs? "typedef int (*F)(int); F fp; int main(void) { void *v = (void *)fp; return v != 0; }").map
  (fun ms => ms.any (holds · "J.5.7") && !ms.any (holds · "F3b")) == some true
#guard (msgs? "typedef int (*F)(int); F fp; int main(void) { int *v = (int *)fp; return v != 0; }").map
  (fun ms => ms.any (holds · "J.5.7") && !ms.any (holds · "F3b")) == some true
#guard msgs? "typedef int (*F)(int); F fp; int main(void) { return fp == (void *)0; }" == some []
#guard msgs? "typedef int (*F)(int); F fp; int main(void) { F q = (F)(void *)0; return q != 0; }" == some []
#guard (msgs? "typedef int (*F)(int); F fp; int main(void) { unsigned char b[8]; __builtin_memcpy(b, fp, 8); return b[0]; }").map
  (fun ms => ms.any (fun m => holds m "('&fp')" && holds m "J.5.7") && !ms.any (holds · "F3b")) == some true
#guard msgs? "typedef int (*F)(int); F fp; int main(void) { return (void *)0 == fp; }" == some []
#guard msgs? "typedef int (*F)(int); F fp; int main(void) { return (void *)0 != fp; }" == some []
-- Implicit conversions of a function pointer to `void *` other than in
-- `(void *)0 == p` (constraint violations GCC accepts) are J.5.7's.
#guard (msgs? "int f(int x) { return x; } int main(void) { void *v = f; return v != 0; }").map
  (fun ms => ms.any (holds · "J.5.7") && !ms.any (holds · "F3b")) == some true
#guard (msgs? "typedef int (*F)(int); F fp; void *vp; int main(void) { return vp == fp; }").map
  (fun ms => ms.any (holds · "J.5.7") && !ms.any (holds · "F3b")) == some true
#guard (msgs? "typedef int (*F)(int); F fp; int main(void) { return ((const void *)0) == fp; }").map
  (fun ms => ms.any (holds · "J.5.7") && !ms.any (holds · "F3b")) == some true
-- An identity cast of a refused function pointer type keeps its reason.
#guard (msgs? "typedef int (*V)(int, long double); V p; void g(void) { (void)(V)p; }").map
  (fun ms => ms.any (holds · "identity cast of a pointer to a function")) == some true
-- An identity cast of a slice function pointer type, which #808 left
-- refused, as fn-ptr F3b-i (#782) does: its message names the later
-- stage of F3b that admits it (#712).
#guard (msgs? "typedef int (*F)(int); static int f(int x) { return x; } F p; int main(void) { p = (F)f; return p(0); }").map
  (fun ms => ms.any (holds · "identity cast of a pointer to a function) is outside the slice (#808 admits the identity casts of object pointers only) until a later stage of fn-ptr F3b (#712)")) == some true
-- Up to typedef spelling (C17 6.7.8p3), as the frontend classifies it.
#guard (msgs? "typedef int T; typedef int (*V)(T, long double); typedef int (*W)(int, long double); V p; void g(void) { (void)(W)p; }").map
  (fun ms => ms.any (holds · "identity cast of a pointer to a function")) == some true
-- A pointer to a qualified function type says so (C17 6.7.3p9), not
-- that its function type is the slice's.
#guard (msgs? "typedef int FT(int); int main(void) { const FT *p = 0; return p != 0; }").map
  (fun ms => ms.any (holds · "points to a qualified function type") && !ms.any (holds · "is the slice's")) == some true
#guard (msgs? "typedef int (*F)(int); int main(void) { F q = (F)(const void *)0; return q != 0; }").map
  (fun ms => ms.any (holds · "J.5.7") && !ms.any (holds · "F3b")) == some true
#guard (msgs? "typedef int (*F)(int); int main(void) { F q = (F)(void *)(int *)0; return q != 0; }").map
  (fun ms => ms.any (holds · "J.5.7") && !ms.any (holds · "F3b")) == some true
/-! A refused type does not hide its operation's reason (`refusedOpWhy`,
`checkNoVoidArith` on the raw type), and every signature type at fault is
named (`fnPtrTyMsg`). -/
#guard (msgs? "int (*p)(int, long double); int main(void) { (void)(p + 1); p++; return 0; }").map
  (fun ms => (ms.filter (holds · "arithmetic on a pointer to a function (a GNU extension)")).length == 2) == some true
-- And on a pointer of an admitted function-pointer type (`Ty.fn`), each
-- form refused alone (C17 6.5.6p2-3, 6.5.16.2p1 ask an object pointer;
-- fn-ptr F3a's twenty-sixth review): `+` either way round, `-` of an
-- integer and of two pointers, `++`, `--`, `+=` and `-=`.
#guard ["p = p + 1;", "p = 1 + p;", "p = p - 1;", "(void)(p - q);", "p++;", "--p;", "p += 1;", "p -= 1;"].all fun e =>
  (msgs? s!"typedef int (*F)(int); int f(int x) \{ return x; } int g(void) \{ F p = f, q = f; {e} return p(0); }").map
    (fun ms => !ms.isEmpty && ms.all (holds · "arithmetic on a pointer to a function (a GNU extension)")) == some true
#guard (msgs? "typedef int (*F)(int); F p; int main(void) { __int128 c = (__int128)p; return 0; }").map
  (fun ms => ms.any (holds · "until fn-ptr F5")) == some true
-- `&f` of a variadic function, at a pointer to its type, is in the slice
-- since fn-ptr F3d; a variadic signature's other parts are still named.
#guard ids? "int f(int x, ...); typedef int (*V)(int, ...); int main(void) { V e = &f; return 0; }" == some []
#guard (msgs? "double (*p)(__int128, ...); int main(void) { return 0; }").map
  (fun ms => ms.any fun m => !holds m "variadic" && !holds m "its result" &&
    holds m "its parameter 1 has type '__int128'") == some true
-- A `long double` result is still named (fn-ptr F3c admits `float` and
-- `double` only).
#guard (msgs? "long double (*p)(__int128, ...); int main(void) { return 0; }").map
  (fun ms => ms.any fun m => !holds m "variadic" && holds m "its result has type 'long double'" &&
    holds m "its parameter 1 has type '__int128'") == some true

/-! A call through a pointer to a function type outside `Ty.fn` reports
the pointer's type (`slice.type`, `fnPtrTyMsg`), not the generic callee
message: here a `long double` parameter. A variadic one is in `Ty.fn`
since fn-ptr F3d, and one without a prototype since fn-ptr F3e, and a call through it with an integer argument gets the indirect
call's message (`Slice.unprotoIndirectMsg`). A pointer whose function
type is the slice's, refused for another reason (here `volatile`, at its
declaration), says so. -/
#guard (msgs? "int (*p)(int, long double); int main(void) { return p(1, 2.0L); }").map
  (fun ms => ms.any fun m => m.startsWith "the called pointer has type" && holds m "long double") == some true
#guard (msgs? "int (*p)(); int main(void) { return p(1); }").map
  (fun ms => ms.any fun m => holds m "a call without a prototype through a pointer" && holds m "an integer or floating argument") == some true
#guard ids? "int (*p)(); int main(void) { void *v = 0; return p() + p(v, &v); }" == some []
-- (Since fn-ptr F3b-i, `CType.fnTyOut`: the volatile declaration's
-- message is the generic one, naming the qualifier, not the function
-- type.)
#guard (msgs? "int (* volatile p)(int); int main(void) { return p(1); }").map
  (fun ms => ms.any (holds · "volatile") && !ms.any (holds · "a pointer to a function type:")) == some true

/-! Names of GNU builtins the unit declares (lean-c-frontend #477,
pinned since #1096): an object or a parameter of such a name shadows the
builtin, as in GCC 14, and the intake judges it as any other. The
frontend refuses an external redeclaration of a builtin itself
(tests/intake/reject/fnptr-builtin-*.c, builtin-name-attr.c); the
accepted forms are tests/intake/accept/builtin-name-*.c. -/
#guard ids? "static void noop(void) {} int main(void) { void (*__builtin_trap)(void) = noop; __builtin_trap(); return 0; }" == some []
#guard ids? "static int g(int __builtin_x) { return __builtin_x; } int main(void) { return g(0); }" == some []
#guard ids? "int main(void) { int __builtin_constant_p = 0; return __builtin_constant_p; }" == some []
#guard ids? "int main(void) { enum { __builtin_popcount = 0 }; return __builtin_popcount; }" == some []
#guard ids? "typedef int __builtin_xyz; int main(void) { __builtin_xyz v = 0; return v; }" == some []

/-- The lines and messages of `check`, or `none` if elaboration failed. -/
private def lineMsgs? (src : String) : Option (List (Nat × String)) :=
  (elab? src).map fun p => (check p).toList.map fun r => (r.loc.map (·.line) |>.getD 0, r.message)

/-! A null pointer that is no null pointer constant (`(void *)(void *)0`,
C17 6.3.2.3p3), which the frontend converts by `pointerToPointer` since
pin bump 4 (#1121, #1168), is refused converted to a pointer to a
function, as a conversion between a pointer to a function and one to
`void` (J.5.7):
initialised, assigned, compared, as a conditional's arm and cast;
`(void *)0` and `0` stay admitted. -/
#guard ["F p = (void *)(void *)0;", "F p; p = (void *)(void *)0;", "F p = f; if (p == (void *)(void *)0) return 1;",
    "F p = f; if ((void *)(void *)0 == p) return 1;",
    "F p = c ? f : (void *)(void *)0;", "F p = (F)(void *)(void *)0;"].all
  fun b => (msgs? s!"typedef int (*F)(int); static int f(int x) \{ return x; } int g(int c) \{ {b} return 0; }").map
    (fun ms => ms.any (fun m => holds m "between a pointer to a function and a pointer to an object or to void" && holds m "J.5.7")) == some true
-- Such a conditional has type `void *`, so a call through it is the
-- frontend's refusal (`expr.call`).
#guard msgs? "typedef int (*F)(int); static int f(int x) { return x; } int g(int c) { return (c ? f : (void *)(void *)0)(0); }" == none
-- At file scope, and to a function pointer type refused for another
-- reason (`refusedOpWhy`), the same diagnostic.
#guard ["typedef int (*F)(int); static F p = (void *)(void *)0; int main(void) { return p != 0; }",
    "typedef int (*V)(int, long double); int main(void) { V p = (void *)(void *)0; return p != 0; }"].all
  fun src => (msgs? src).map
    (fun ms => ms.any (fun m => holds m "between a pointer to a function and a pointer to an object or to void" && holds m "J.5.7")) == some true
#guard ["F p = (void *)0;", "F p = 0;", "F p = f; if (p == (void *)0) return 1;", "F p = c ? f : (void *)0;",
    "F p = (F)(void *)0;"].all
  fun b => msgs? s!"typedef int (*F)(int); static int f(int x) \{ return x; } int g(int c) \{ {b} return 0; }" == some []

/-! A K&R definition's parameter holding a pointer to a function, and an
argument holding one in a call without a prototype, are each refused at
their own line (`checkFunction`'s `checkSigTy`, `checkUnprotoArgs`); the
same argument passed as a `void *` is admitted. -/
#guard (lineMsgs? "typedef int (*F)(int);\nstatic int g(p) F *p; { return (*p)(0); }\nstatic int h(int x) { return x; }\nint main(void) { F q = h; return g(&q); }").map
  (fun ms => ms.any (fun (l, m) => l == 2 && holds m "a parameter of 'g'") &&
    ms.any (fun (l, m) => l == 4 && holds m "called without a prototype")) == some true
#guard ids? "typedef int (*F)(int);\nstatic int g(p) void *p; { return (*(F *)p)(0); }\nstatic int h(int x) { return x; }\nint main(void) { F q = h; return g((void *)&q); }" == some []

/-! ### Functions without a prototype (the `functions` unblocker, PR B) -/

private def uintQ : QualType := .mk (.int .uint) {} none
private def chQ' : QualType := .mk (.int .char) {} none
private def unprotoTy : FunType := .mk intQ [] false false

/-- A parameter declared with type `q`, passed as `q`. -/
private def knrParam (n : String) (q : QualType) : Param :=
  { var := { name := n, type := q, align := 4, loc := at_ "t.c" }, incoming := q }

/-- `static int g(a) T a; { return 0; }` for each `T` of `ps`, a K&R
definition without a prototype (`knr`), or `T g() { ... }` (`ps` empty). -/
private def knrFn (ps : List QualType) (knr : Bool := true) (linkage : Linkage := .internal) : FunctionDecl :=
  { mkFn "g" "t.c" linkage [] #[] ret0 with
    type := unprotoTy,
    body := some { params := (ps.zipIdx.map fun (q, i) => knrParam s!"a{i}" q).toArray, locals := #[], knr, body := ret0 } }

/-- **A direct call without a prototype** (`Slice.unprotoCallOk`): of a
unit's definition `g`, with as many arguments as parameters of
compatible types, is accepted (an `int`, a `long`, none); with another
number of arguments, an `int` for an `unsigned int` (an exception of
C17 6.5.2.2p6, refused), or of a function the unit only declares, with
an argument, it is not (with none, `int g(); ... g()`, it is: the
declaration case of `unprotoCallOk`, which asks for no argument); nor is a call through a prototype `int (char)` of a `char`
definition without one (`C.funCompat` of the declared types: `char`
changes under the promotions), or through a type without a prototype
that has a parameter list (the frontend gives it none), or through a
type without a prototype of a definition whose type has one (`int f();`
then `int f(int x) { ... }`, a slice restriction). -/
theorem unproto_call_checked :
    [unprotoCallOk #[knrFn [intQ]] vaFn unprotoTy #[i0],
      unprotoCallOk #[knrFn [lQ]] vaFn unprotoTy #[l0],
      unprotoCallOk #[knrFn [] false] vaFn unprotoTy #[],
      unprotoCallOk #[knrFn [intQ, intQ]] vaFn unprotoTy #[i0],
      unprotoCallOk #[knrFn [] false] vaFn unprotoTy #[i0],
      unprotoCallOk #[knrFn [uintQ]] vaFn unprotoTy #[i0],
      unprotoCallOk #[{ knrFn [intQ] with body := none }] vaFn unprotoTy #[i0],
      unprotoCallOk #[] vaFn unprotoTy #[i0],
      unprotoCallOk #[knrFn [chQ']] vaFn (.mk intQ [chQ'] false true) #[i0],
      unprotoCallOk #[knrFn [intQ]] vaFn (.mk intQ [intQ] false false) #[i0],
      unprotoCallOk #[{ knrFn [intQ] with type := .mk intQ [intQ] false true }] vaFn unprotoTy #[i0],
      unprotoCallOk #[{ knrFn [] with body := none }] vaFn unprotoTy #[],
      unprotoCallOk #[{ knrFn [] with body := none }] vaFn (.mk intQ [] false true) #[]] =
    [true, true, true, false, false, false, false, false, false, false, false, true, false] := by
  decide +kernel

/-- `R g();`, an external declaration without a prototype of result `r`. -/
private def unprotoDecl (r : QualType) : FunctionDecl :=
  { knrFn [] (linkage := .external) with body := none, definition := .none, type := .mk r [] false false }

/-- **A function without a prototype passes `Slice.checkFunction` as a
definition of the unit**, of any linkage, **or as a declaration with an
integer, real floating or `void` result** (`Slice.unprotoDeclOk`; a
direct call of it must pass no argument, `unprotoCallOk`, and its address
is refused, `unprotoDeclAddr`): a static and an external
K&R definition pass, and so do a static and an external `int g();` (a
unit that calls the static one without defining it still gets
`slice.static`, C17 6.9p3); a K&R definition with a prototype does not.
The other results are `unproto_decl_result_checked`'s. -/
theorem unproto_function_checked :
    (idsOf (checkFunction #[] (knrFn [intQ])).rejections,
      idsOf (checkFunction #[] (knrFn [intQ] (linkage := .external))).rejections,
      idsOf (checkFunction #[] { knrFn [intQ] with body := none, definition := .none }).rejections,
      idsOf (checkFunction #[] { knrFn [intQ] (linkage := .external) with body := none, definition := .none }).rejections,
      idsOf (checkFunction #[] { knrFn [intQ] with type := .mk intQ [intQ] false true }).rejections) =
    ([], [], [], [], ["slice.function"]) := by
  decide +kernel

/-- `unproto_function_checked`'s declarations of other results: of
`int *` and of a structure, refused (with the structure's other
refusals, of a result outside the slice); an external K&R definition of
an `int *` result is admitted (`unprotoDeclOk` is for declarations, a
definition needs none of it). -/
theorem unproto_decl_result_checked :
    ((idsOf (checkFunction #[] (unprotoDecl (.mk (.pointer intQ) {} none))).rejections).contains "slice.function",
      (idsOf (checkFunction #[] (unprotoDecl (.mk (.composite 0) {} none))).rejections).contains "slice.function",
      idsOf (checkFunction #[] { knrFn [intQ] (linkage := .external) with
        type := .mk (.mk (.pointer intQ) {} none) [] false false }).rejections) =
    (true, true, []) := by
  decide +kernel

/-- `Slice.unprotoDeclOk`'s shape: no parameter list and no ellipsis
(synthetic types: the frontend gives no declaration without a prototype
either), as well as the result. -/
theorem unproto_decl_shape_checked :
    (unprotoDeclOk (.mk intQ [] false false), unprotoDeclOk (.mk intQ [intQ] false false),
      unprotoDeclOk (.mk intQ [] true false)) = (true, false, false) := by
  decide +kernel

/-- **The refusal a call without a prototype gets** (`Slice.checkUnprotoCall`):
a direct call of a function the unit does not declare, or only
declares without a prototype, and one through
another C name of an `__asm__`-labelled symbol, get the general message;
a call through a pointer (no named callee) gets the indirect one, which
the software tracker credits to calls through function pointers. -/
theorem unproto_call_message :
    ((checkUnprotoCall #[] #[] (at_ "t.c") vaFn unprotoTy #[i0]).rejections.toList.map (·.message),
      (checkUnprotoCall #[] #[{ knrFn [intQ] (linkage := .external) with body := none, definition := .none }] (at_ "t.c")
        vaFn unprotoTy #[i0]).rejections.toList.map (·.message),
      (checkUnprotoCall #[] #[] (at_ "t.c")
        (.mk (.conv .functionDecay (.mk (.var (.global "g" (some "h"))) intQ .lvalue (at_ "t.c")) false false [])
          intQ .rvalue (at_ "t.c")) unprotoTy #[i0]).rejections.toList.map (·.message),
      (checkUnprotoCall #[] #[] (at_ "t.c") (.mk (.var (.global "p" none)) intQ .rvalue (at_ "t.c")) unprotoTy
        #[i0]).rejections.toList.map (·.message)) =
    ([unprotoMsg], [unprotoMsg], [unprotoMsg], [unprotoIndirectMsg]) := by
  decide +kernel

/-! ### Calls through a pointer to a function type without a prototype (fn-ptr F3e) -/

private def fpQ : QualType := .mk (.pointer (.mk (.function unprotoTy) {} none)) {} none
private def fppQ : QualType := .mk (.pointer fpQ) {} none
private def argOf (q : QualType) : Expr := .mk (.var (.global "a" none)) q .rvalue (at_ "t.c")
/-- A callee that is not a function's name: a pointer object `p`. -/
private def pE : Expr := .mk (.var (.global "p" none)) fpQ .rvalue (at_ "t.c")

/-- **A call without a prototype through a pointer** (`Slice.unprotoCallOk`,
`Slice.unprotoIndirectOk`): with no argument, or with pointers to object
types or to `void` (a pointer to a pointer to a function among them), up
to `maxCallArgs` of them, it is in the slice; with an `int` argument, a
pointer to a function, one argument too many, or through a type without
a prototype that has a parameter list, it is not. Through a prototype it
is, as before. -/
theorem unproto_indirect_checked :
    [unprotoCallOk #[] pE unprotoTy #[],
      unprotoCallOk #[] pE unprotoTy #[argOf vpQ],
      unprotoCallOk #[] pE unprotoTy #[argOf vpQ, argOf fppQ],
      unprotoCallOk #[] pE unprotoTy ((List.replicate maxCallArgs (argOf vpQ)).toArray),
      unprotoCallOk #[] pE unprotoTy #[i0],
      unprotoCallOk #[] pE unprotoTy #[argOf fpQ],
      unprotoCallOk #[] pE unprotoTy ((List.replicate (maxCallArgs + 1) (argOf vpQ)).toArray),
      unprotoCallOk #[] pE (.mk intQ [vpQ] false false) #[argOf vpQ],
      unprotoCallOk #[] pE (.mk intQ [intQ] false true) #[i0]] =
    [true, true, true, true, false, false, false, false, true] := by
  decide +kernel

/-- **The twin walk of a call through `int (*)()`** (`Slice.callTwin?`):
with a `struct S *` argument (entry 0), the call's type at its
arguments (`callType`) names entry 0, which the callee's type does not;
with entry 0 not twinned, nothing is found. -/
theorem fnptr_twin_unproto_call :
    ((Expr.twin? (fun c => c == 0) (fun _ => false) (.mk (.call pE #[argOf sPtrQ] unprotoTy false) intQ .rvalue (at_ "t.c"))).isSome,
      (Expr.twin? (fun c => c == 1) (fun _ => false) (.mk (.call pE #[argOf sPtrQ] unprotoTy false) intQ .rvalue (at_ "t.c"))).isSome) =
    (true, false) := by
  decide +kernel

/-- **The address of a function the unit only declares without a
prototype is refused** (`Slice.unprotoDeclAddr`, `slice.function`):
`int g();` declared, not defined; not a K&R definition's, nor a
declaration's whose merged type has a prototype, nor an unknown name's. -/
theorem unproto_decl_addr_checked :
    (idsOf (unprotoDeclAddr #[{ knrFn [] with body := none, definition := .none }] (at_ "t.c") "g").rejections,
      idsOf (unprotoDeclAddr #[knrFn []] (at_ "t.c") "g").rejections,
      idsOf (unprotoDeclAddr #[{ knrFn [] with body := none, definition := .none, type := .mk intQ [] false true }]
        (at_ "t.c") "g").rejections,
      idsOf (unprotoDeclAddr #[] (at_ "t.c") "g").rejections) =
    (["slice.function"], [], [], []) := by
  decide +kernel

/-- **The callee of a call that is not direct is walked**
(`Slice.compNode`'s `.call` arm): `(&g)()`, with `int g();` declared and
not defined, takes the address `unprotoDeclAddr` refuses, though the
call itself, through `int (*)()` with no argument, is in the slice; the
direct call `g()` is not walked and passes. -/
theorem unproto_callee_walked :
    (idsOf (compExpr #[] #[] #[{ knrFn [] with body := none, definition := .none }] (.mk
        (.call (.mk (.addrOf (.mk (.var (.global "g" none)) intQ .lvalue (at_ "t.c"))) fpQ .rvalue (at_ "t.c"))
          #[] unprotoTy false) intQ .rvalue (at_ "t.c"))).rejections,
      idsOf (compExpr #[] #[] #[{ knrFn [] with body := none, definition := .none }] (.mk
        (.call vaFn #[] unprotoTy false) intQ .rvalue (at_ "t.c"))).rejections) =
    (["slice.function"], []) := by
  decide +kernel

-- The address of a function the unit only declares without a prototype
-- (`void ping();`, `Slice.unprotoDeclOk`, #1349) is refused wherever it
-- is not a direct callee (`Slice.unprotoDeclAddr`, `slice.function`):
-- decayed, through unary `&`, kept in `void (*)()` and called with an
-- argument, and in a static initialiser. Controls: the direct
-- zero-argument call; the address of a K&R definition of the unit; and
-- of a declaration whose merged type has a prototype.
#guard ids? "void ping(); void (*fp)(void); int main(void) { fp = (void (*)(void))ping; return 0; }" == some ["slice.function"]
#guard ids? "void ping(); void (*fp)(void); int main(void) { fp = (void (*)(void))&ping; return 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { void (*gp)() = ping; int x = 5; gp(&x); return 0; }" == some ["slice.function"]
#guard ids? "void ping(); static void (*gp)() = ping; int main(void) { return gp != 0; }" == some ["slice.function"]
-- Callee wrappers are not direct calls: `(&ping)()`, `(*ping)()`,
-- `(&*ping)()`, and comma and conditional callees take the address;
-- `(ping)()` is the direct call. So do a block-scope static initialiser
-- and a selected `_Generic` arm; `sizeof &ping` and an unselected arm
-- evaluate nothing (C17 6.5.3.4p2, 6.5.1.1p3) and are admitted.
#guard ids? "void ping(); int main(void) { (&ping)(); return 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { (*ping)(); return 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { (&*ping)(); return 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { (0, ping)(); return 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { int c = 1; (c ? ping : ping)(); return 0; }" == some ["slice.function", "slice.function"]
#guard ids? "void ping(); int main(void) { static void (*gp)() = ping; return gp != 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { void (*gp)() = _Generic(0, int: ping); return gp != 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { (ping)(); return 0; }" == some []
#guard ids? "void ping(); int main(void) { return sizeof &ping != sizeof(void (*)(void)); }" == some []
#guard ids? "void ping(); int main(void) { return _Generic(0, int: 0, long: ping); }" == some []
-- Through an `__asm__` label: a reference is by symbol (`VarRef.global`'s
-- first field, lean-c-frontend Ast/Expr.lean), as `unprotoDeclAddr` and
-- `unprotoCallOk` look it up, so the label does not hide the declaration.
#guard ids? "void ping() __asm__(\"pong\"); void (*fp)(void); int main(void) { fp = (void (*)(void))ping; return 0; }" == some ["slice.function"]
#guard ids? "void ping(); int main(void) { ping(); return 0; }" == some []
#guard ids? "void ping() { } int main(void) { void (*gp)() = ping; gp(); return 0; }" == some []
#guard ids? "void ping(); void ping(void); int main(void) { void (*gp)() = ping; gp(); return 0; }" == some []

-- Refused only for its number of arguments: the call-argument bound,
-- not fn-ptr F3e's restriction on their types (`unprotoIndirectCountMsg`).
theorem unproto_indirect_count_msg :
    ((checkUnprotoCall #[] #[] (at_ "t.c") pE unprotoTy ((List.replicate (maxCallArgs + 1) (argOf vpQ)).toArray)).rejections.toList.map (·.message),
      (checkUnprotoCall #[] #[] (at_ "t.c") pE unprotoTy ((List.replicate (maxCallArgs + 1) i0).toArray)).rejections.toList.map (·.message)) =
    ([unprotoIndirectCountMsg (maxCallArgs + 1)], [unprotoIndirectMsg]) := by
  decide +kernel

/-- **A pointer to a function type without a prototype is a slice type**
when the type lists no parameter (`T (*)()`), not when its
`FunType.params` is not empty or it is variadic, synthetic forms the
frontend does not produce (`CType.slice?`, and
`CType.vmSlice?` alike; `fnSigWhy`'s reason). -/
theorem unproto_ptr_slice :
    ((QualType.slice? #[] fpQ).isSome, (QualType.slice? #[] fppQ).isSome,
      (QualType.slice? #[] (.mk (.pointer (.mk (.function (.mk intQ [intQ] false false)) {} none)) {} none)).isSome,
      (QualType.vmSlice? #[] fpQ).isSome,
      (QualType.vmSlice? #[] (.mk (.pointer (.mk (.function (.mk intQ [intQ] false false)) {} none)) {} none)).isSome,
      (QualType.slice? #[] (.mk (.pointer (.mk (.function (.mk intQ [] true false)) {} none)) {} none)).isSome) =
    (true, true, false, true, false, false) := by
  decide +kernel

#guard ((fnSigWhy #[] 4 (.mk intQ [intQ] false false)).splitOn "without a prototype that lists").length > 1
#guard ((fnSigWhy #[] 4 unprotoTy).splitOn "without a prototype").length == 1

/-- `void g(void (*)(int));` then `void g(q cb) { }`, a definition with
a prototype whose parameter `cb` is declared with the type `q`: the
function's type is the prototyped one. -/
private def mergedFn (q : QualType) : FunctionDecl :=
  let fpi : QualType := .mk (.pointer (.mk (.function (.mk (.mk .void {} none) [intQ] false true)) {} none)) {} none
  { mkFn "g" "t.c" .external [] #[] ret0 with
    type := .mk (.mk .void {} none) [fpi] false true,
    body := some { params := #[knrParam "cb" q], locals := #[], knr := false, body := ret0 } }

/-- `void (*)()`. -/
private def vfpQ : QualType :=
  .mk (.pointer (.mk (.function (.mk (.mk .void {} none) [] false false)) {} none)) {} none

/-- **A definition whose parameter's type has another slice type than
its function type's**, from a nested prototype (`void g(void (*)(int));
void g(void (*cb)()) { }`: compatible, C17 6.7.6.3p15, with different
slice types), is refused (`Slice.checkProtoParams`); with the same
parameter type it is not. -/
theorem unproto_param_merge_checked :
    (idsOf (checkProtoParams #[] (mergedFn vfpQ) ((mergedFn vfpQ).body.getD default)).rejections,
      idsOf (checkProtoParams #[] (mergedFn (mergedFn fpQ).type.params.head!) ((mergedFn (mergedFn fpQ).type.params.head!).body.getD default)).rejections) =
    (["slice.function"], []) := by
  decide +kernel

/-- `mergedFn` with its function type's parameter `m`. -/
private def mergedFnAt (m q : QualType) : FunctionDecl :=
  { mergedFn q with type := .mk (.mk .void {} none) [m] false true }

/-- `void (*)(volatile int *)`. -/
private def vfpVolQ : QualType :=
  .mk (.pointer (.mk (.function (.mk (.mk .void {} none)
    [.mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none] false true)) {} none)) {} none

/-- **The same at the volatile-aware view** (#1190 (a)): a definition's
parameter `void (*cb)()` against a merged `void (*)(volatile int *)`,
which has no strict slice type, so that a strict comparison would exempt
the pair, is refused (`Slice.checkProtoParams` compares `sliceV?`); the
agreeing pair is not. -/
theorem unproto_param_merge_checked_vol :
    (idsOf (checkProtoParams #[] (mergedFnAt vfpVolQ vfpQ) ((mergedFnAt vfpVolQ vfpQ).body.getD default)).rejections,
      idsOf (checkProtoParams #[] (mergedFnAt vfpVolQ vfpVolQ) ((mergedFnAt vfpVolQ vfpVolQ).body.getD default)).rejections) =
    (["slice.function"], []) := by
  decide +kernel

/-- A declaration of `g` at `t.c`, as `DeclLoc`s count them. -/
private def dl : DeclLoc := { loc := at_ "t.c", scope := .file, status := .declaration, storage := .none }

/-- **A definition whose type may differ from its composite type**
(`Slice.checkRedeclShape`, decision 72): a parameter declared `void
(*)()` where the merged type has `void (*)(int)` is refused (and, with
`void (**)()` against `void (**)(void)`, of one slice type, which
`checkProtoParams` takes, too: the source guards below); with the merged
type's own parameter type it is not; a definition returning
`int (*)()` is refused with another declaration and not without. -/
theorem redecl_shape_checked :
    (idsOf (checkRedeclShape (mergedFn vfpQ)).rejections,
      idsOf (checkRedeclShape (mergedFn (mergedFn fpQ).type.params.head!)).rejections,
      idsOf (checkRedeclShape { mergedFn (mergedFn fpQ).type.params.head! with
        type := .mk fpQ [(mergedFn fpQ).type.params.head!] false true, declLocs := #[dl, dl] }).rejections,
      idsOf (checkRedeclShape { mergedFn (mergedFn fpQ).type.params.head! with
        type := .mk fpQ [(mergedFn fpQ).type.params.head!] false true, declLocs := #[dl] }).rejections) =
    (["slice.function"], [], ["slice.function"], []) := by
  decide +kernel

-- The two shapes Codex round 3 on #1356 found, refused; without the later
-- declaration, admitted; a prototype before the definition with the same
-- nested prototypes, admitted.
#guard ids? "static void f(void (**p)()) { (void)p; } int main(void) { void (*q)(void (**)(int)) = f; void (*x)(int) = 0; q(&x); return 0; } static void f(void (**p)(void));" == some ["slice.function"]
#guard ids? "static void f(void (**p)()) { (void)p; } int main(void) { void (*q)(void (**)(int)) = f; void (*x)(int) = 0; q(&x); return 0; }" == some []
#guard ids? "typedef int (*U)(); typedef int (*Z)(void); typedef int (*I)(int); static U f(void) { return 0; } int main(void) { I (*p)() = f; p(); return 0; } static Z f(void);" == some ["slice.function"]
#guard ids? "typedef int (*U)(); typedef int (*I)(int); static U f(void) { return 0; } int main(void) { I (*p)() = f; p(); return 0; }" == some []
#guard ids? "static void f(void (*cb)(int)); static void f(void (*cb)(int)) { (void)cb; } int main(void) { f(0); return 0; }" == some []

-- A parameter declared with a type outside the slice for another reason
-- (a qualifier, an attribute) is refused by its own checks, not as
-- differing in having a prototype (`checkProtoParams`).
#guard anyMsg? "void f(volatile int p) { (void)p; }" "differ in having a prototype" == some false
#guard (ids? "void f(volatile int p) { (void)p; }").map (·.contains "slice.volatile") == some true
#guard anyMsg? "void f(volatile double p) { (void)p; }" "differ in having a prototype" == some false
#guard (ids? "void f(volatile double p) { (void)p; }").map (·.contains "slice.volatile") == some true
#guard anyMsg? "typedef int A __attribute__((aligned(8))); void f(A p) { (void)p; }" "differ in having a prototype" == some false
#guard (ids? "typedef int A __attribute__((aligned(8))); void f(A p) { (void)p; }").map (·.contains "slice.type") == some true
#guard anyMsg? "void g(void (*)(int)); void g(void (*cb)()) { (void)cb; }" "but with different slice types" == some true
-- The same with the type outside the slice on the function type's side
-- (an over-aligned pointee on the prior declaration, kept in the
-- composite type; Codex round 2 on #1356), alone and inside a callback
-- whose prototypes agree.
#guard anyMsg? "typedef int A __attribute__((aligned(8))); void f(A *p); void f(int *p) { (void)p; }" "differ in having a prototype" == some false
#guard (ids? "typedef int A __attribute__((aligned(8))); void f(A *p); void f(int *p) { (void)p; }").map (·.contains "slice.type") == some true
#guard anyMsg? "typedef int A __attribute__((aligned(8))); void f(void (*cb)(A *)); void f(void (*cb)(int *)) { (void)cb; }" "differ in having a prototype" == some false
#guard (ids? "typedef int A __attribute__((aligned(8))); void f(void (*cb)(A *)); void f(void (*cb)(int *)) { (void)cb; }").map (·.contains "slice.type") == some true

/-- `static int g(a) float a; { return 0; }`, `a` passed as a `double`. -/
private def knrFltFn : FunctionDecl :=
  let pa : Param := { knrParam "a" fltQ with incoming := dblQ }
  { knrFn [] with body := some { params := #[pa], locals := #[], knr := true, body := ret0 } }

/-- A K&R `float` parameter passed as a `double`: without the floats
flag both types are outside the slice, and the parameter is still
refused as passed with another type (`slice.function`, besides the
types' `slice.type`); a `double` one passed as itself is refused for its
type alone. -/
theorem unproto_param_passed :
    ((idsOf (checkFunction #[] knrFltFn).rejections).contains "slice.function",
      (idsOf (checkFunction #[] (knrFn [dblQ])).rejections).contains "slice.function",
      (idsOf (checkFunction #[] (knrFn [dblQ])).rejections).contains "slice.type") = (true, false, true) := by
  decide +kernel

/-! ### The VLA statements' and nodes' operands (pre-7b-4a)

While `slice.vla` refuses every VLA statement and node, the intake's
other checks reach the expressions only those statements and nodes
contain (docs/design/VLA.md, section 3.1, *The ordinary traversal*, *The
composite walkers*, *The decision-72 passes*): a bound, a canonical size,
a stride, the value of a `vlaExit` return. A fixture asserts the
operand's own diagnostic beside `slice.vla`; its control, where it has
one, changes the operand so that that diagnostic goes, and asserts that
the control elaborates, is still refused (`slice.vla`), and lacks the
diagnostic, each separately. -/

/-- The rejections of `check`, with their messages. -/
private def idMsgs? (src : String) : Option (List (String × String)) :=
  (elab? src).map fun p => (check p).toList.map fun r => (r.id, r.message)

/-- `check` reports `slice.vla`, and a rejection `id` whose message
contains `frag`. -/
private def vlaAnd (id frag : String) (src : String) : Bool :=
  match idMsgs? src with
  | some rs => rs.any (fun r => r.1 == id && (r.2.splitOn frag).length > 1) && rs.any (·.1 == "slice.vla")
  | none => false

/-- `check` reports a rejection `id` whose message contains `frag`. -/
private def hasMsg (id frag : String) (src : String) : Bool :=
  match idMsgs? src with
  | some rs => rs.any fun r => r.1 == id && (r.2.splitOn frag).length > 1
  | none => false

/-- `check` reports `slice.vla`. -/
private def hasVla (src : String) : Bool := (ids? src).any (·.contains "slice.vla")

/-- `check` reports `slice.vla`, and no rejection `id`. -/
private def vlaOnly (id : String) (src : String) : Bool :=
  match ids? src with
  | some rs => rs.contains "slice.vla" && !rs.contains id
  | none => false

private def ldCall : String := "a call has type 'long double'"

-- The ordinary traversal (`checkStmt`, `checkExpr`): a call of a
-- `long double` function, outside the slice, only in a declarator's bound
-- (`vlaBound`), a type name's bound (`vlaBoundExpr`), a `vmPtrAdd`'s index
-- and a `vlaExit` return.
#guard vlaAnd "slice.type" ldCall "long double g(void); int f(void) { int a[(g(), 1)]; return sizeof a; }"
#guard vlaAnd "slice.type" ldCall "long double g(void); int f(void) { return (int)sizeof(int[(g(), 1)]); }"
#guard vlaAnd "slice.conv" "from 'long double'" "long double g(void); int f(int n, int (*p)[n]) { return (p + (int)g()) != 0; }"
#guard vlaAnd "slice.type" ldCall "long double g(void); int f(int n) { int a[n]; a[0] = 1; return (int)g(); }"

-- Their controls, with an in-slice callee.
private def boundCtl : String := "int g(void); int f(void) { int a[(g(), 1)]; return sizeof a; }"
private def typeNameCtl : String := "int g(void); int f(void) { return (int)sizeof(int[(g(), 1)]); }"
private def indexCtl : String := "long g(void); int f(int n, int (*p)[n]) { return (p + (int)g()) != 0; }"
private def exitCtl : String := "long g(void); int f(int n) { int a[n]; a[0] = 1; return (int)g(); }"
#guard (elab? boundCtl).isSome
#guard hasVla boundCtl
#guard !hasMsg "slice.type" ldCall boundCtl
#guard (elab? typeNameCtl).isSome
#guard hasVla typeNameCtl
#guard !hasMsg "slice.type" ldCall typeNameCtl
#guard (elab? indexCtl).isSome
#guard hasVla indexCtl
#guard !hasMsg "slice.conv" "from 'long double'" indexCtl
#guard (elab? exitCtl).isSome
#guard hasVla exitCtl
#guard !hasMsg "slice.type" ldCall exitCtl

/-- The VLA statements' operands, on hand-built ASTs: a `long double`
operand (`ld0`) only there is refused for its type (`slice.type`) beside
the VLA refusal, an `int` one (`i0`) is not. -/
theorem vla_bound_operand_checked :
    (idsOf (check (inBody #[.vlaBound "b" ld0])), idsOf (check (inBody #[.vlaBound "b" i0]))) =
      (["slice.vla", "slice.type"], ["slice.vla"]) := by
  decide +kernel

theorem vla_alloc_operand_checked :
    (idsOf (check (inBody #[.vlaAlloc "a" ld0 16])), idsOf (check (inBody #[.vlaAlloc "a" i0 16]))) =
      (["slice.vla", "slice.type"], ["slice.vla"]) := by
  decide +kernel

theorem vla_exit_operand_checked :
    (idsOf (check (inBody #[.vlaExit #["a"] (.ret (some ld0))])),
      idsOf (check (inBody #[.vlaExit #["a"] (.ret (some i0))]))) =
      (["slice.vla", "slice.type"], ["slice.vla"]) := by
  decide +kernel

/-- The VLA expression nodes' operands: `vlaSizeof`'s size, both of a
`vlaBoundExpr`'s, and the `vmPtr*` nodes', a stride among them. -/
theorem vla_sizeof_operand_checked :
    (idsOf (check (inBody #[.expr (ex (.vlaSizeof intQ ld0) ulQ)])),
      idsOf (check (inBody #[.expr (ex (.vlaSizeof intQ i0) ulQ)]))) =
      (["slice.vla", "slice.type"], ["slice.vla"]) := by
  decide +kernel

theorem vla_bound_expr_operands_checked :
    (idsOf (check (inBody #[.expr (ex (.vlaBoundExpr "b" ld0 i0) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vlaBoundExpr "b" i0 ld0) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vlaBoundExpr "b" i0 i0) intQ)]))) =
      (["slice.vla", "slice.type"], ["slice.vla", "slice.type"], ["slice.vla"]) := by
  decide +kernel

theorem vm_ptr_add_operands_checked :
    (idsOf (check (inBody #[.expr (ex (.vmPtrAdd i0 i0 ld0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrAdd i0 i0 i0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrDiff i0 ld0 i0) intQ)]))) =
      (["slice.vla", "slice.type"], ["slice.vla"], ["slice.vla", "slice.type"]) := by
  decide +kernel

theorem vm_ptr_update_operands_checked :
    (idsOf (check (inBody #[.expr (ex (.vmPtrCompoundAssign i0 i0 ld0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrIncDec true true i0 ld0) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrIncDec true true i0 i0) intQ)]))) =
      (["slice.vla", "slice.type"], ["slice.vla", "slice.type"], ["slice.vla"]) := by
  decide +kernel

-- The composite walkers (`compStmt`, `compNode`): a member of a packed
-- structure (`slice.member`) only in a declarator's bound, a type name's
-- bound and a `vlaExit` return's value.
private def packedS : String := "struct __attribute__((packed)) S { char c; int n; }; "
private def memberMsg : String := "a member of a structure or union outside the slice"
#guard vlaAnd "slice.member" memberMsg (packedS ++ "int f(struct S *p) { int a[p->n]; a[0] = 1; return a[0]; }")
#guard vlaAnd "slice.member" memberMsg (packedS ++ "int f(struct S *p) { return (int)sizeof(int[p->n]); }")
#guard vlaAnd "slice.member" memberMsg (packedS ++ "int f(struct S *p, int n) { int a[n]; a[0] = 1; return p->n; }")
#guard vlaOnly "slice.member" (packedS ++ "int f(struct S *p, int n) { int a[n]; a[0] = 1; return p != 0; }")

-- The decision-72 passes (`d72Stmt`, `Stmt.addrLocals`): the bound of
-- a declarator (`vlaBound`) is a full expression, refused as the same
-- bound in a type name already is (`slice.builtin-rmw`); so is a `vlaExit`
-- return's value; and the address `&i` taken only in a bound makes `i`'s
-- `++` one the builtin may reach (with `&j` there instead, it is not).
private def rmwMsg : String := "an overflow builtin and a '++', '--' or compound assignment"
#guard vlaAnd "slice.builtin-rmw" rmwMsg
  "int f(void) { int i = 0; (void)sizeof(int[(i++ + __builtin_add_overflow(5, 0, &i), 2)]); return i; }"
#guard vlaAnd "slice.builtin-rmw" rmwMsg
  "int f(void) { int i = 0; { int a[(i++ + __builtin_add_overflow(5, 0, &i), 2)]; a[0] = 1; } return i; }"
#guard vlaOnly "slice.builtin-rmw"
  "int f(void) { int i = 0; { int a[(i + __builtin_add_overflow(5, 0, &i), 2)]; a[0] = 1; } return i; }"
#guard vlaAnd "slice.builtin-rmw" rmwMsg
  "int f(int n) { int i = 0; int a[n]; a[0] = 1; return i++ + __builtin_add_overflow(5, 0, &i); }"
#guard vlaOnly "slice.builtin-rmw"
  "int f(int n) { int i = 0; int a[n]; a[0] = 1; return i + __builtin_add_overflow(5, 0, &i); }"
#guard vlaAnd "slice.builtin-rmw" rmwMsg ("void use(int *); int f(void) { int i = 0, j; { int a[(use(&i), 1)]; a[0] = 0; } " ++
  "(void)(i++ + __builtin_add_overflow(1, 0, &j)); return 0; }")
#guard vlaOnly "slice.builtin-rmw" ("void use(int *); int f(void) { int i = 0, j; { int a[(use(&j), 1)]; a[0] = 0; } " ++
  "(void)(i++ + __builtin_add_overflow(1, 0, &j)); return 0; }")

-- The updates' own read and write (`ExprNode.facts`): `p++` and `p += 1`
-- on a pointer to a VLA, unsequenced with a call and a later read of `p`
-- that C17 may order after the call's body (6.5.2.2p10, 6.5.2.4p2,
-- 6.5.13p4, 6.5.16.2p3), are `slice.call-order`; with no access to `p`
-- beside the call they are not.
private def callOrderMsg : String := "an expression with a call, and a write inside it"
/-- `vmPtrIncDec` and `vmPtrCompoundAssign` beside a call (pre-7b-4a). -/
theorem vla_update_facts : True := by
  run_tac do
    let pre := "int one(void); int f(int n) { int a[2][n]; int (*p)[n] = a; return "
    unless vlaAnd "slice.call-order" callOrderMsg (pre ++ "(p++, 0) + (one() && p != a); }") &&
        vlaAnd "slice.call-order" callOrderMsg (pre ++ "(p += 1, 0) + (one() && p != a); }") &&
        vlaOnly "slice.call-order" (pre ++ "(p++, 0) + one(); }") &&
        vlaOnly "slice.call-order" (pre ++ "(p += 1, 0) + one(); }") do
      throwError "the VLA updates' facts"
  trivial

/-! #### The VLA operands, position by position (pre-7b-4a, round 1)

Hand-built ASTs, and elaborated operands grafted into hand-built VLA
statements and nodes (`graft`), for the positions the source fixtures
above leave open. -/

/-- The remaining operand positions of the `vmPtr*` nodes, a `long
double` operand (`ld0`) in each, with an in-slice control for each node:
`vmPtrAdd`'s pointer and index, `vmPtrDiff`'s left operand and stride,
`vmPtrCompoundAssign`'s destination and index, `vmPtrIncDec`'s lvalue. -/
theorem vm_ptr_positions_checked :
    [idsOf (check (inBody #[.expr (ex (.vmPtrAdd ld0 i0 i0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrAdd i0 ld0 i0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrDiff ld0 i0 i0) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrDiff i0 i0 ld0) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrDiff i0 i0 i0) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrCompoundAssign ld0 i0 i0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrCompoundAssign i0 ld0 i0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrCompoundAssign i0 i0 i0 false) intQ)])),
      idsOf (check (inBody #[.expr (ex (.vmPtrIncDec true true ld0 i0) intQ)]))] =
    [["slice.vla", "slice.type"], ["slice.vla", "slice.type"], ["slice.vla", "slice.type"],
      ["slice.vla", "slice.type"], ["slice.vla"], ["slice.vla", "slice.type"],
      ["slice.vla", "slice.type"], ["slice.vla"], ["slice.vla", "slice.type"]] := by
  decide +kernel

/-- Both float branches of the traversal (`checkAt false`, `checkAt
true`): a `double` operand (`d0`), outside the slice without floats and
in it with them, is refused for its type only without floats, so each
branch passes its own flag to the operand. -/
theorem vla_operands_both_float_branches :
    [idsOf (checkAt false (inBody #[.vlaBound "b" d0])), idsOf (checkAt true (inBody #[.vlaBound "b" d0])),
      idsOf (checkAt false (inBody #[.vlaAlloc "a" d0 16])), idsOf (checkAt true (inBody #[.vlaAlloc "a" d0 16])),
      idsOf (checkAt false (inBody #[.expr (ex (.vmPtrAdd i0 i0 d0 false) intQ)])),
      idsOf (checkAt true (inBody #[.expr (ex (.vmPtrAdd i0 i0 d0 false) intQ)])),
      idsOf (checkAt false (inBody #[.expr (ex (.vlaSizeof intQ d0) ulQ)])),
      idsOf (checkAt false (inBody #[.vlaExit #["a"] (.ret (some d0))])),
      idsOf (checkAt false (inBody #[.vlaBound "b" i0]))] =
    [["slice.vla", "slice.type"], ["slice.vla"], ["slice.vla", "slice.type"], ["slice.vla"],
      ["slice.vla", "slice.type"], ["slice.vla"], ["slice.vla", "slice.type"],
      ["slice.vla", "slice.type"], ["slice.vla"]] := by
  decide +kernel

/-- The same pairs for the other arms that pass the flag on: a `vlaExit`'s
jump, `vlaSizeof`'s size, a `vlaBoundExpr`'s, and an operand of
`vmPtrDiff`, `vmPtrCompoundAssign` and `vmPtrIncDec`: the `double`
operand's `slice.type` without floats only. -/
theorem vla_operands_float_pairs :
    [idsOf (checkAt false (inBody #[.vlaExit #["a"] (.ret (some d0))])),
      idsOf (checkAt true (inBody #[.vlaExit #["a"] (.ret (some d0))])),
      idsOf (checkAt true (inBody #[.expr (ex (.vlaSizeof intQ d0) ulQ)])),
      idsOf (checkAt false (inBody #[.expr (ex (.vlaBoundExpr "b" d0 i0) intQ)])),
      idsOf (checkAt true (inBody #[.expr (ex (.vlaBoundExpr "b" d0 i0) intQ)])),
      idsOf (checkAt false (inBody #[.expr (ex (.vmPtrDiff i0 d0 i0) intQ)])),
      idsOf (checkAt true (inBody #[.expr (ex (.vmPtrDiff i0 d0 i0) intQ)])),
      idsOf (checkAt false (inBody #[.expr (ex (.vmPtrCompoundAssign i0 d0 i0 false) intQ)])),
      idsOf (checkAt true (inBody #[.expr (ex (.vmPtrCompoundAssign i0 d0 i0 false) intQ)])),
      idsOf (checkAt false (inBody #[.expr (ex (.vmPtrIncDec true true i0 d0) intQ)])),
      idsOf (checkAt true (inBody #[.expr (ex (.vmPtrIncDec true true i0 d0) intQ)]))] =
    [["slice.vla", "slice.type"], ["slice.vla"], ["slice.vla"], ["slice.vla", "slice.type"], ["slice.vla"],
      ["slice.vla", "slice.type"], ["slice.vla"], ["slice.vla", "slice.type"], ["slice.vla"],
      ["slice.vla", "slice.type"], ["slice.vla"]] := by
  decide +kernel

/-- `f`'s references (`Result.refs`), which decide the used declarations
`checkAt` checks: a callee named only in a declarator's bound or a type
name's bound is among them. -/
private def fRefs? (src : String) : Option (List String) :=
  (elab? src).bind fun p => (p.functions.find? (·.name == "f")).map fun f => (checkFunction #[] f true).refs.toList
#guard (fRefs? "int g(void); int f(void) { int a[(g(), 1)]; return sizeof a; }").any (·.contains "g")
#guard (fRefs? "int g(void); int f(void) { return (int)sizeof(int[(g(), 1)]); }").any (·.contains "g")
#guard (fRefs? "int g(void); int f(void) { int a[2]; return sizeof a; }").any (!·.contains "g")
-- The used-declaration check consumes them (`checkAt`): a weak `g`
-- called only in a declarator's bound or a type name's bound is refused
-- for its attribute (`slice.attribute`); unused, it is not.
private def weakG : String := "int g(void) __attribute__((weak)); "
#guard (ids? (weakG ++ "int f(void) { int a[(g(), 1)]; return sizeof a; }")).any (·.contains "slice.attribute")
#guard (ids? (weakG ++ "int f(void) { return (int)sizeof(int[(g(), 1)]); }")).any (·.contains "slice.attribute")
#guard ids? (weakG ++ "int f(void) { int a[2]; return sizeof a; }") == some []

/-- `src` elaborated, with each `return e;` of `f`'s body replaced by the
statements `mk e` and `return 0;`. -/
private def graft (src : String) (mk : Expr → Array Stmt) : Option Program :=
  (elab? src).map fun p => { p with functions := p.functions.map fun f =>
    if f.name != "f" then f else { f with body := f.body.map fun b => { b with body := match b.body with
      | .block xs ss => .block xs (ss.flatMap fun
        | .ret (some e) => (mk e).push (.ret (some i0))
        | s => #[s])
      | s => s } } }

-- The composite walkers' other routes: a packed structure's member
-- (`slice.member`) as an allocation's size (`compStmt`), `vlaSizeof`'s
-- size, a `vlaBoundExpr`'s remainder, and an operand of each `vmPtr*`
-- node (`compNode`); an `int` in its place is the control.
private def pn : String := packedS ++ "int f(struct S *p) { return p->n; }"
#guard [(graft pn fun e => #[.vlaAlloc "a" e 16]),
  (graft pn fun e => #[.expr (ex (.vlaSizeof intQ e) ulQ)]),
  (graft pn fun e => #[.expr (ex (.vlaBoundExpr "b" i0 e) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrAdd e i0 i0 false) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrDiff e i0 i0) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrCompoundAssign e i0 i0 false) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrIncDec true true e i0) intQ)])].all
    (·.any fun p => idsOf (check p) == ["slice.vla", "slice.member"])
-- Each other operand of the `vmPtr*` nodes, one per probe: `vmPtrAdd`'s
-- and `vmPtrCompoundAssign`'s index and stride, `vmPtrDiff`'s right
-- operand and stride, `vmPtrIncDec`'s stride.
#guard [(graft pn fun e => #[.expr (ex (.vmPtrAdd i0 e i0 false) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrAdd i0 i0 e false) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrCompoundAssign i0 e i0 false) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrCompoundAssign i0 i0 e false) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrDiff i0 e i0) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrDiff i0 i0 e) intQ)]),
  (graft pn fun e => #[.expr (ex (.vmPtrIncDec true true i0 e) intQ)])].all
    (·.any fun p => idsOf (check p) == ["slice.vla", "slice.member"])
-- A flexible array member (C17 6.7.2.1p18) only in a type name's bound.
#guard (ids? "struct F { int n; int a[]; }; int f(struct F *p) { return (int)sizeof(int[p->a[0]]); }").any
  fun r => r.contains "slice.vla" && r.contains "slice.member"
#guard (graft pn fun _ => #[.vlaAlloc "a" i0 16, .expr (ex (.vlaSizeof intQ i0) ulQ),
  .expr (ex (.vmPtrIncDec true true i0 i0) intQ)]).any fun p =>
    (idsOf (check p)).contains "slice.vla" && !(idsOf (check p)).contains "slice.member"

-- The decision-72 pass of an allocation's size (`d72Stmt`, `vlaAlloc`):
-- the bound fixture's expression as the size is `slice.builtin-rmw`; its
-- read-only variant is not.
#guard (graft "int f(void) { int i = 0; return (i++ + __builtin_add_overflow(5, 0, &i), 2); }"
  fun e => #[.vlaAlloc "a" e 16]).any fun p => idsOf (check p) == ["slice.vla", "slice.builtin-rmw"]
#guard (graft "int f(void) { int i = 0; return (i + __builtin_add_overflow(5, 0, &i), 2); }"
  fun e => #[.vlaAlloc "a" e 16]).any fun p => idsOf (check p) == ["slice.vla"]

-- The confinement the passes forward (`conf`): the address of a union's
-- member reached through a pointer (`up->i`, not `C.rootedLv`), passed to
-- an external `peek` only in a declarator's bound, a `vlaExit` return or
-- an allocation's size, is `slice.union-addr`; to a static `peek` that
-- only reads through it, it is not.
private def uS : String := "union U { int i; short s; } u, *up = &u; "
private def extPeek : String := uS ++ "int peek(int *p); "
private def stPeek : String := uS ++ "static int peek(int *p) { return *p; } "
private def boundPeek : String := "int f(void) { int a[peek(&up->i) + 1]; a[0] = 0; return a[0]; }"
private def exitPeek : String := "int f(int n) { int a[n]; a[0] = 1; return peek(&up->i); }"
private def allocPeek (pre : String) : Option Program :=
  graft (pre ++ "int f(void) { return peek(&up->i) + 1; }") fun e => #[.vlaAlloc "a" e 16]
#guard (ids? (extPeek ++ boundPeek)).any (·.contains "slice.union-addr")
#guard (ids? (stPeek ++ boundPeek)).any fun r => r.contains "slice.vla" && !r.contains "slice.union-addr"
#guard (ids? (extPeek ++ exitPeek)).any (·.contains "slice.union-addr")
#guard (ids? (stPeek ++ exitPeek)).any fun r => r.contains "slice.vla" && !r.contains "slice.union-addr"
#guard (allocPeek extPeek).any fun p => idsOf (check p) == ["slice.vla", "slice.union-addr"]
#guard (allocPeek stPeek).any fun p => idsOf (check p) == ["slice.vla"]

/-- `&i`. -/
private def addrI : Expr :=
  ex (.addrOf (.mk (.var (.local "i")) intQ .lvalue (at_ "t.c"))) (.mk (.pointer intQ) {} none)

/-- The addresses an allocation's size and a `vlaExit`'s jump take
(`Stmt.addrLocals`). -/
theorem vla_addr_locals :
    (Stmt.addrLocals (.vlaAlloc "a" addrI 16), Stmt.addrLocals (.vlaExit #["a"] (.ret (some addrI))),
      Stmt.addrLocals (.vlaAlloc "a" i0 16)) = (["i"], ["i"], []) := by
  decide +kernel

/-- A pointer to a VLA, `p` (`vlaPtrLv`'s type), a `size_t` read of `b`, a
`*q` of that type, and `u.m`, a member of a union of that type (`uCs`). -/
private def pQ : QualType :=
  .mk (.pointer (.mk (.array intQ (.variable "__vla_bound.0")) {} none)) {} none
private def vpLv : Expr := .mk (.var (.local "p")) pQ .lvalue (at_ "t.c")
private def bRd : Expr := ex (.conv .lvalue (.mk (.var (.local "b")) ulQ .lvalue (at_ "t.c")) false false []) ulQ
private def qDeref : Expr :=
  let ppQ : QualType := .mk (.pointer pQ) {} none
  .mk (.deref (ex (.conv .lvalue (.mk (.var (.local "q")) ppQ .lvalue (at_ "t.c")) false false []) ppQ) false) pQ
    .lvalue (at_ "t.c")
private def uCs : Array Composite :=
  #[{ tag := none, isUnion := true, members := #[], size := 8, align := 8, complete := true,
      hasFlexibleArray := false, packed := false }]
private def uMem : Expr := .mk (.member (.mk (.var (.local "u")) intQ .lvalue (at_ "t.c")) 0 0) pQ .lvalue (at_ "t.c")

/-- The summary `ExprNode.facts` gives an update, the fields its VLA
branches set: the root's read and write, the read-modify-writes, the
writes through a union member and through what may overlap another
object, the writes counted, and the accesses. -/
private def summ (n : ExprNode) (root : Bool := false) :=
  let f := ExprNode.facts uCs #[] [] true n root
  (f.rootRead, f.rootWrite, f.rmw, f.unionWrite, f.riskyWrite, f.nWrites, f.accs)

private def pAcc : Access := (some (true, "p"), none)

-- `vmPtrIncDec` and `vmPtrCompoundAssign`: at the root, a root read and
-- write of `p` and nothing else; nested, a read-modify-write of `p`; of
-- `*q`, a risky write of an unnamed object beside the read of `q`; of
-- `u.m`, a union write; with the stride `b`, `b`'s read among the
-- accesses.
#guard summ (.vmPtrIncDec true true vpLv i0) true == (some pAcc, some pAcc, [], false, false, 0, [])
#guard summ (.vmPtrIncDec true true vpLv i0) == (none, none, [some "p"], false, false, 1, [(pAcc, 1)])
#guard summ (.vmPtrIncDec true true qDeref i0) ==
  (none, none, [none], false, true, 1, [((none, none), 1), ((some (true, "q"), none), 1)])
#guard summ (.vmPtrIncDec true true uMem i0) == (none, none, [none], true, true, 1, [((some (true, "u"), none), 1)])
#guard summ (.vmPtrIncDec true true vpLv bRd) ==
  (none, none, [some "p"], false, false, 1, [(pAcc, 1), ((some (true, "b"), some 8), 1)])
#guard summ (.vmPtrCompoundAssign vpLv i0 i0 false) true == (some pAcc, some pAcc, [], false, false, 0, [])
#guard summ (.vmPtrCompoundAssign vpLv i0 i0 false) == (none, none, [some "p"], false, false, 1, [(pAcc, 1)])
#guard summ (.vmPtrCompoundAssign qDeref i0 i0 false) ==
  (none, none, [none], false, true, 1, [((none, none), 1), ((some (true, "q"), none), 1)])
#guard summ (.vmPtrCompoundAssign uMem i0 i0 false) ==
  (none, none, [none], true, true, 1, [((some (true, "u"), none), 1)])
#guard summ (.vmPtrCompoundAssign vpLv i0 bRd false) ==
  (none, none, [some "p"], false, false, 1, [(pAcc, 1), ((some (true, "b"), some 8), 1)])

/-- The nested writes of `f`'s `return` value (wrapped in a `vlaExit`
when the function has a VLA), as `fullChecks` computes
them (with a call, `track`): the access each writes and whether a call
not sequenced with it may run when it does (`NestedWrite.reach`). -/
private def retWrites? (src : String) : Option (List (Option (Bool × String) × Bool)) :=
  (elab? src).bind fun p => (p.functions.find? (·.name == "f")).bind fun f => f.body.bind fun b =>
    match b.body with
    | .block _ ss => ss.findSome? fun
      | .ret (some e) | .vlaExit _ (.ret (some e)) =>
        some ((Expr.facts p.composites p.enums (Stmt.addrLocals b.body) true e (root := true)).nestedWrites.map
          fun w => (w.access.1, w.reach))
      | _ => none
    | _ => none

-- A nested `p += 1` on a pointer to a VLA (`vmPtrCompoundAssign`) beside
-- a call `g()`, not sequenced with it (C17 6.5.2.2p10, 6.5.16.2p3): still
-- refused (`slice.vla`), and its write is a nested write that the call
-- may reach; with no call beside it, it is not reached.
private def vmCallSrc : String :=
  "int g(void); int f(int n) { int a[2][n]; int (*p)[n] = a; return ((p += 1) != a) + g(); }"
#guard (elab? vmCallSrc).isSome
#guard hasVla vmCallSrc
#guard retWrites? vmCallSrc == some [(some (true, "p"), true)]
#guard retWrites? "int g(void); int f(int n) { int a[2][n]; int (*p)[n] = a; return ((p += 1) != a) + 1; }" ==
  some [(some (true, "p"), false)]
-- A call in the update's own operand (`*(one(), &p)`, C17 6.5.17p2,
-- 6.5.2.2p10) may run when its write does (`reach`); through `*&p` there
-- is none. Both update constructors.
private def vmPre : String := "int one(void); int f(int n) { int a[2][n]; int (*p)[n] = a; return "
#guard retWrites? (vmPre ++ "((*(one(), &p))++ != a); }") == some [(none, true)]
#guard retWrites? (vmPre ++ "((*&p)++ != a); }") == some [(some (false, "p"), false)]
#guard retWrites? (vmPre ++ "((*(one(), &p)) += 1) != a; }") == some [(none, true)]
#guard retWrites? (vmPre ++ "((*&p) += 1) != a; }") == some [(some (false, "p"), false)]
-- A call-free nested update's access is among those no call may run with
-- (`FullFacts.accsN`); at the root, it is not counted.
#guard (ExprNode.facts uCs #[] [] true (.vmPtrIncDec true true vpLv i0)).accsN == [(pAcc, 1)]
#guard (ExprNode.facts uCs #[] [] true (.vmPtrCompoundAssign vpLv i0 i0 false)).accsN == [(pAcc, 1)]
#guard (ExprNode.facts uCs #[] [] true (.vmPtrIncDec true true vpLv i0) true).accsN == []
#guard (ExprNode.facts uCs #[] [] true (.vmPtrCompoundAssign vpLv i0 i0 false) true).accsN == []

/-! ### `prune` keeps the backing global of a retained `vmStatic` marker

A system header's `h` with a block-scope `static` pointer to a VLA type,
reached only through its marker (`vmStatic`, which `C.stmtRefs` does not
count; `Slice.stmtVmStatics` does), elaborated outside the driver profile
(`Elab.elaborate {}`, which elaborates VLAs): with `h` called from the
main file, the pruned unit keeps the lifted global and passes the
frontend's checker, and the intake still refuses it; with `h` unused,
both go. The marker may be in a statement expression of `h`'s return
value (`vmStaticHdrNested`), which the intake refuses for the statement
expression (`slice.expr`) rather than for the marker inside it
(docs/design/VLA.md, section 3.1; C17 6.7.6.2p2). -/

private def vmStaticHdr (caller : String) : String :=
  "# 1 \"/usr/include/h.h\" 1 3\n" ++
  "static inline int h(int n) { typedef int Row[n]; static Row *p; return n; }\n" ++
  "# 2 \"t.c\" 2\n" ++ caller

private def vmStaticHdrNested (caller : String) : String :=
  "# 1 \"/usr/include/h.h\" 1 3\n" ++
  "static inline int h(int n) { return ({ typedef int Row[n]; static Row *p; n; }); }\n" ++
  "# 2 \"t.c\" 2\n" ++ caller

/-- The symbols of the globals `prune` keeps, whether the pruned unit
passes `checkWellTyped`, and the intake's rejections. -/
private def prunedVm? (src : String) : Option (List String × Bool × List String) :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else
  let (q, rs) := intake sys.contains p
  some (q.globals.toList.map (·.symbol), Check.checkWellTyped Target.x86_64_linux q matches .ok (),
    rs.toList.map (·.id))

/-- The marker is the only mention of the lifted static in `h`'s body. -/
private def markerOnly? (src : String) : Option (List String × Bool) :=
  (elab? src).bind fun p => (p.functions.find? (·.name == "h")).bind fun f => f.body.map fun b =>
    (stmtVmStatics b.body, (VerifiedCC.C.stmtRefs b.body).contains "p.h.0")

#guard markerOnly? (vmStaticHdr "int f(void) { return h(1); }\n") == some (["p.h.0"], false)
#guard prunedVm? (vmStaticHdr "int f(void) { return h(1); }\n") ==
  some (["p.h.0"], true, ["slice.type", "slice.vla", "slice.vla"])
#guard prunedVm? (vmStaticHdr "int f(void) { return 0; }\n") == some ([], true, [])
#guard markerOnly? (vmStaticHdrNested "int f(void) { return h(1); }\n") == some (["p.h.0"], false)
#guard prunedVm? (vmStaticHdrNested "int f(void) { return h(1); }\n") ==
  some (["p.h.0"], true, ["slice.type", "slice.expr"])
#guard prunedVm? (vmStaticHdrNested "int f(void) { return 0; }\n") == some ([], true, [])
-- The marker in a statement expression of a local's initialiser, and of a
-- compound literal's (`initVmStatics`).
private def vmStaticHdrIn (body caller : String) : String :=
  "# 1 \"/usr/include/h.h\" 1 3\n" ++ "static inline int h(int n) { " ++ body ++ " }\n" ++ "# 2 \"t.c\" 2\n" ++ caller
private def initBody : String := "int x = ({ typedef int Row[n]; static Row *p; n; }); return x;"
private def litBody : String := "return (int){ ({ typedef int Row[n]; static Row *p; n; }) };"
#guard prunedVm? (vmStaticHdrIn initBody "int f(void) { return h(1); }\n") ==
  some (["p.h.0"], true, ["slice.type", "slice.expr"])
#guard prunedVm? (vmStaticHdrIn litBody "int f(void) { return h(1); }\n") ==
  some (["p.h.0"], true, ["slice.type", "slice.expr"])
#guard prunedVm? (vmStaticHdrIn initBody "int f(void) { return 0; }\n") == some ([], true, [])
#guard prunedVm? (vmStaticHdrIn litBody "int f(void) { return 0; }\n") == some ([], true, [])

/-! ### Variably modified types (pre-7b-4b)

The slice's views of the variably modified types
(`Slice.QualType.vmSlice?`, `vlaObject?`, `liftedSlice?`,
`liftedObject?`), the holdback that refuses them until the VLA lift
(`slice.vla`, `QualType.vmHeld`), `Typed`'s VLA facts behind its `vla`
flag, and `Scoped`'s traversal of the VLA statements and nodes
(docs/design/VLA.md, section 3.1). -/

private def vlaN : QualType := .mk (.array intQ (.variable "b")) {} none
private def vlaStar : QualType := .mk (.array intQ .unspecified) {} none
private def ptrTo (q : QualType) : QualType := .mk (.pointer q) {} none
private def incomplete (q : QualType) : QualType := .mk (.array q .incomplete) {} none

-- `int (*)[n]` and its `[*]` view are one type, a pointer to a run-time
-- length, which `slice?` does not have; `int (*)` is unchanged.
#guard QualType.vmSlice? #[] (ptrTo vlaN) == some (.ptr (.vla (.int .int)))
#guard QualType.vmSlice? #[] (ptrTo vlaStar) == some (.ptr (.vla (.int .int)))
#guard QualType.slice? #[] (ptrTo vlaN) == none
#guard QualType.vmSlice? #[] (ptrTo intQ) == QualType.slice? #[] (ptrTo intQ)
#guard QualType.vmSlice? #[] (ptrTo (arrOf vlaN 2)) == some (.ptr (.arr (.vla (.int .int)) 2))
-- A VLA object: `int a[n]`, `int a[2][n][3]`; not `[*]`, nor a fixed array.
#guard QualType.vlaObject? #[] vlaN == some (.vla (.int .int))
#guard QualType.vlaObject? #[] (arrOf (.mk (.array (arrOf intQ 3) (.variable "b")) {} none) 2) ==
  some (.arr (.vla (.arr (.int .int) 3)) 2)
#guard QualType.vlaObject? #[] vlaStar == none
#guard QualType.vlaObject? #[] (arrOf intQ 2) == none
-- A lifted declaration's erased type: a pointer to an incomplete row, and a
-- fixed array of them.
#guard QualType.liftedSlice? #[] (ptrTo (incomplete intQ)) == some (.ptr (.vla (.int .int)))
#guard QualType.liftedObject? #[] (arrOf (ptrTo (incomplete intQ)) 2) == some (.ptr (.vla (.int .int)), 2)
#guard QualType.vmSlice? #[] (ptrTo (incomplete intQ)) == none
-- The holdback.
#guard !QualType.vmHeld #[] intQ && QualType.vmHeld #[] (ptrTo vlaStar) && QualType.vmHeld #[] vlaN

-- A unit whose only VLA is a variably modified prototype is still
-- refused, for the type (`slice.vla`), not `slice.type`.
#guard (ids? "int g(int (*)[*]); int f(void) { return g(0); }").any fun r =>
  r.contains "slice.vla" && !r.contains "slice.type"

/-- `Typed.checkAt` with `vla`, and `Scoped.check`, of a frontend unit. -/
private def vlaTyped? (src : String) : Option (Bool × Bool × Bool × Bool) :=
  (elab? src).map fun p => (VerifiedCC.Frontend.Typed.check p,
    VerifiedCC.Frontend.Typed.checkAt true p (vla := true), VerifiedCC.Frontend.Typed.checkAt false p (vla := true),
    VerifiedCC.Proof.Progress.Scoped.check p)

-- The pinned example: `Typed.check` (at `vla := false`, until 7b) refuses
-- it; with `vla`, both float branches accept it, and so does `Scoped`.
#guard vlaTyped? "int f(int n) { int a[n]; a[0] = 1; return a[0]; }" == some (false, true, true, true)
-- A VM parameter's two views (`int (*)[*]` in the signature, `int (*)[n]`
-- in the body), on a definition and on an actual call of it.
#guard vlaTyped? "int g(int n, int (*p)[n]) { return p[0][0]; }" == some (false, true, true, true)
#guard vlaTyped? ("int g(int n, int (*p)[n]) { return p[0][0]; } " ++
  "int f(int n) { int a[2][n]; a[0][0] = 1; return g(n, a); }") == some (false, true, true, true)
-- A VLA of rows, and one in a loop left by `break` (a `vlaExit`).
#guard vlaTyped? "int f(int n) { int a[n][3]; a[0][1] = 1; return a[0][1]; }" == some (false, true, true, true)
#guard vlaTyped? "int f(int n) { for (int i = 0; i < 2; i++) { int a[n]; a[0] = i; if (i) break; } return 0; }" ==
  some (false, true, true, true)

/-- `x`, read. -/
private def rd (x : String) (q : QualType := intQ) : Expr :=
  ex (.conv .lvalue (.mk (.var (.local x)) q .lvalue (at_ "t.c")) false false []) q

/-- `Scoped.check` of `int f(void) { body }`. -/
private def scopedBody (body : Stmt) : Bool :=
  VerifiedCC.Proof.Progress.Scoped.check (unit #[mkFn "f" "t.c" .external [] #[] body])

-- The `Scoped` oracle (C17 6.2.1p4, p7, 6.2.4p6): a `vlaBoundExpr` whose
-- size reads `x` after `x`'s block has ended is out of scope, inside it is
-- not; so is a bound object no block declares; an array freed before its
-- allocation is out of scope, after it is not.
/-- Both scope walkers, `Scoped.check` and `Typed.stmtScoped` with `vla`,
of `int f(void) { s }`. -/
private def bothScoped (s : Stmt) : Bool × Bool :=
  (scopedBody s, VerifiedCC.Frontend.Typed.stmtScoped [] s true)

#guard bothScoped (.block #["b"] #[.block #["x"] #[.expr i0], .expr (ex (.vlaBoundExpr "b" (rd "x") i0) intQ)]) ==
  (false, false)
#guard bothScoped (.block #["b"] #[.block #["x"] #[.expr (ex (.vlaBoundExpr "b" (rd "x") i0) intQ)]]) == (true, true)
#guard bothScoped (.block #[] #[.expr (ex (.vlaBoundExpr "b" i0 i0) intQ)]) == (false, false)
#guard bothScoped (.block #["b"] #[.expr (ex (.vlaBoundExpr "b" i0 i0) intQ)]) == (true, true)
#guard bothScoped (.block #["b"] #[.vlaFree #["a"], .vlaAlloc "a" (rd "b" ulQ) 4]) == (false, false)
#guard bothScoped (.block #["b"] #[.vlaBound "b" i0, .vlaAlloc "a" (rd "b" ulQ) 4, .vlaFree #["a"]]) == (true, true)
#guard bothScoped (.block #[] #[.vlaBound "b" i0]) == (false, false)
#guard bothScoped (.block #["b"] #[.vlaBound "b" i0]) == (true, true)

-- The holdback changes only the identifier of a type's refusal: a type
-- the VLA recognisers admit is `slice.vla` (`typeReject`), in `checkTy`
-- and `checkObjTy`, where it was `slice.type`; any other type outside the
-- slice is still `slice.type`.
#guard ((checkTy #[] (at_ "t.c") "x" (ptrTo vlaN)).rejections.toList.map (·.id)) == ["slice.vla"]
#guard ((checkTy #[] (at_ "t.c") "x" ldQ).rejections.toList.map (·.id)) == ["slice.type"]
#guard ((checkObjTy #[] (at_ "t.c") "x" vlaN).rejections.toList.map (·.id)) == ["slice.vla"]
#guard ((checkObjTy #[] (at_ "t.c") "x" ldQ).rejections.toList.map (·.id)) == ["slice.type"]

-- Units with no VLA keep their verdicts, of `Slice.check` and of
-- `Typed.check` (which stays at `vla := false`): an accepted unit, and
-- one refused for a `long double` call.
#guard ids? "int g(int x) { return x + 1; } int f(int n) { int a[3]; a[0] = g(n); return a[0]; }" == some []
#guard (elab? "int g(int x) { return x + 1; } int f(int n) { int a[3]; a[0] = g(n); return a[0]; }").any
  VerifiedCC.Frontend.Typed.check
#guard ids? "long double g(void); int f(void) { return (int)g(); }" == some ["slice.conv", "slice.type"]
#guard (elab? "long double g(void); int f(void) { return (int)g(); }").map VerifiedCC.Frontend.Typed.check == some false

/-! #### Round 1 of the review (#1100) -/

/-- The rejections of `checkAt floats`: identifier, line and message. -/
private def rejsAt? (floats : Bool) (src : String) : Option (List (String × Nat × String)) :=
  (elab? src).map fun p => (checkAt floats p).toList.map fun r => (r.id, (r.loc.map (·.line)).getD 0, r.message)

/-- The identifiers of those of `rejsAt?` on line `line` whose message
begins with `pre`. -/
private def idsWith? (floats : Bool) (src pre : String) (line : Nat := 0) : Option (List String) :=
  (rejsAt? floats src).map fun rs =>
    (rs.filter fun r => r.2.2.startsWith pre && (line == 0 || r.2.1 == line)).map (·.1)

-- A trailing argument of a variadic call of a VM pointer type is
-- `slice.vla` in both float modes, from the argument's own refusal
-- (`checkVaArgTy` through `typeReject`); a `long double` one is
-- `slice.type` in both.
private def vaVm : String := "int g(int, ...);\nint f(int n, int (*p)[n]) { return g(0, p); }"
private def vaLd : String := "int g(int, ...);\nint f(void) { long double x = 0; return g(0, x); }"
#guard [false, true].all fun fl => idsWith? fl vaVm "a variadic argument of 'g'" == some ["slice.vla"]
#guard [false, true].all fun fl => idsWith? fl vaLd "a variadic argument of 'g'" == some ["slice.type"]

-- The prototype `int g(int (*)[*])`: its parameter is refused at the
-- declaration (line 1), apart from the call's signature and its null
-- pointer constant (line 2), each `slice.vla`; and `checkFunType`
-- refuses the parameter itself, in both float modes.
private def protoVm : String := "int g(int (*)[*]);\nint f(void) { return g(0); }"
#guard [false, true].all fun fl => idsWith? fl protoVm "a parameter of 'g'" 1 == some ["slice.vla"]
#guard [false, true].all fun fl => idsWith? fl protoVm "a parameter of 'g'" 2 == some ["slice.vla"]
#guard [false, true].all fun fl => idsWith? fl protoVm "the null pointer constant" 2 == some ["slice.vla"]
#guard [false, true].all fun fl => idsWith? fl protoVm "" 1 == some ["slice.vla"]
#guard [false, true].all fun fl =>
  idsOf (checkFunType #[] (at_ "t.c") "g" (.mk intQ [ptrTo vlaStar] false true) fl).rejections == ["slice.vla"] &&
  idsOf (checkFunType #[] (at_ "t.c") "g" (.mk intQ [iptrQ] false true) fl).rejections == []

-- The direct holdback, in both float modes, in `checkTy` and
-- `checkObjTy`: the VLA object and the pointer to one (`[n]` and `[*]`)
-- are `slice.vla`; `long double` and a pointer to an incomplete array
-- `int (*)[]` (no `vmHeld`) are `slice.type`.
#guard [false, true].all fun fl => [ptrTo vlaN, ptrTo vlaStar, vlaN].all fun q =>
  idsOf (checkTy #[] (at_ "t.c") "x" q fl).rejections == ["slice.vla"] &&
  idsOf (checkObjTy #[] (at_ "t.c") "x" q fl).rejections == ["slice.vla"]
#guard [false, true].all fun fl => [ldQ, aupQ].all fun q =>
  idsOf (checkTy #[] (at_ "t.c") "x" q fl).rejections == ["slice.type"] &&
  idsOf (checkObjTy #[] (at_ "t.c") "x" q fl).rejections == ["slice.type"]

-- The projections' boundaries: a fixed dimension is positive (C17
-- 6.7.6.2p1); `vlaArr?` sizes no `[*]` nor `[]` at any depth (p4); the
-- VM views keep the slice's qualifiers, refusing `volatile` and an
-- explicit alignment on the pointer, the array or its element; and a
-- lifted `[*][*]` backing type is a pointer to rows of run-time
-- lengths, held back (`slice.vla`, not the `slice.type` of `int (*)[]`).
#guard QualType.vmSlice? #[] (ptrTo (arrOf vlaN 0)) == none && QualType.vlaObject? #[] (arrOf vlaN 0) == none &&
  QualType.liftedObject? #[] (arrOf (ptrTo vlaN) 0) == none
#guard QualType.vlaObject? #[] (arrOf vlaN 2) == some (.arr (.vla (.int .int)) 2) &&
  QualType.liftedObject? #[] (arrOf (ptrTo vlaN) 2) == some (.ptr (.vla (.int .int)), 2)
#guard QualType.vlaObject? #[] (.mk (.array vlaStar (.variable "b")) {} none) == none &&
  QualType.vlaObject? #[] (.mk (.array (incomplete intQ) (.variable "b")) {} none) == none &&
  QualType.vlaObject? #[] (.mk (.array vlaN (.variable "b")) {} none) == some (.vla (.vla (.int .int)))
private def volQ : Quals := { volatile := true }
private def alQ : Quals := { align := 16 }
#guard [volQ, alQ].all fun q =>
  QualType.vmSlice? #[] (.mk (.pointer vlaN) q none) == none &&
  QualType.vmSlice? #[] (ptrTo (.mk (.array intQ (.variable "b")) q none)) == none &&
  QualType.vmSlice? #[] (ptrTo (.mk (.array (.mk (.int .int) q none) (.variable "b")) {} none)) == none &&
  QualType.vlaObject? #[] (.mk (.array intQ (.variable "b")) q none) == none &&
  QualType.vlaObject? #[] (.mk (.array (.mk (.int .int) q none) (.variable "b")) {} none) == none
private def starStar : QualType := ptrTo (.mk (.array vlaStar .unspecified) {} none)
#guard QualType.liftedSlice? #[] starStar == some (.ptr (.vla (.vla (.int .int)))) && QualType.vmHeld #[] starStar
#guard (elab? "int f(int n) { static int (*p)[n][n]; return 0; }").any fun p => p.globals.map (·.type) == #[starStar]

-- Typed positives for each VLA node, with `vla`, each unit having the
-- node: `vlaSizeof` and `vlaBoundExpr` (a type name's bound), a VLA's
-- `sizeof`, `vmPtrDiff`, `vmPtrCompoundAssign`, `vmPtrIncDec`, and a VM
-- pointer's initialiser by `vmPtrAdd`; and a floating conversion of a
-- type name's `sizeof` (`nodeF`, with floats only).
private def hasNode (src n : String) : Bool :=
  (elab? src).any fun p => (toString (repr p.functions)).contains ("ExprNode." ++ n)
private def vmPos : List (String × List String) :=
  [("int f(int n) { return sizeof(int[n]); }", ["vlaSizeof", "vlaBoundExpr"]),
   ("int f(int n) { int a[n]; return sizeof a; }", ["vlaSizeof"]),
   ("int f(int n, int (*p)[n], int (*q)[n]) { return p - q; }", ["vmPtrDiff"]),
   ("int f(int n, int (*p)[n]) { p += 1; return 0; }", ["vmPtrCompoundAssign"]),
   ("int f(int n, int (*p)[n]) { p++; return 0; }", ["vmPtrIncDec"]),
   ("int f(int n, int (*p)[n]) { int (*q)[n] = p + 1; return q[0][0]; }", ["vmPtrAdd"])]
#guard vmPos.all fun (src, ns) => ns.all (hasNode src) && vlaTyped? src == some (false, true, true, true)
private def fltSizeof : String := "int f(int n) { double d = (double)sizeof(int[n]); return d > 0; }"
#guard hasNode fltSizeof "vlaBoundExpr" && vlaTyped? fltSizeof == some (false, true, false, true)

/-- `Typed.checkAt` with `vla`, at both float flags. -/
private def vmOk (p : Program) : Bool × Bool :=
  (VerifiedCC.Frontend.Typed.checkAt true p (vla := true), VerifiedCC.Frontend.Typed.checkAt false p (vla := true))

/-- `p` with the statements of each function body's block rewritten. -/
private def mapTop (g : Array Stmt → Array Stmt) (p : Program) : Program :=
  { p with functions := p.functions.map fun f => { f with body := f.body.map fun b =>
      { b with body := match b.body with | .block xs ss => .block xs (g ss) | s => s } } }

-- A lifted declaration's marker (`vmStatic`) names a global of no
-- linkage whose erased type is the marker's view, and declares a
-- variably modified object of a fixed size: retargeted to the function
-- `f` with the backing global removed, or with the global of external
-- linkage, or of another type, or with a VLA as the marker's type, the
-- unit is refused; the original is accepted.
private def rowStatic : String := "int f(int n) { typedef int Row[n]; static Row *p; return 0; }"
private def setMarker (sym : Option String) (ty : Option QualType) : Array Stmt → Array Stmt :=
  Array.map fun
    | .vmStatic g t => .vmStatic (sym.getD g) (ty.getD t)
    | s => s
private def hasMarker (p : Program) : Bool :=
  p.functions.any fun f => f.body.any fun b => match b.body with
    | .block _ ss => ss.any (· matches .vmStatic ..)
    | _ => false
#guard (elab? rowStatic).map (fun p => (hasMarker p, vmOk p)) == some (true, true, true)
#guard (elab? rowStatic).map (fun p => vmOk { mapTop (setMarker (some "f") none) p with globals := #[] }) ==
  some (false, false)
#guard (elab? rowStatic).map (fun p => vmOk { p with globals := p.globals.map ({ · with linkage := .external }) }) ==
  some (false, false)
#guard (elab? rowStatic).map (fun p => vmOk { p with globals := p.globals.map ({ · with type := iptrQ }) }) ==
  some (false, false)
#guard (elab? rowStatic).map (fun p => vmOk (mapTop (setMarker none (some vlaN)) p)) == some (false, false)

-- A `vmDecl` declares a variably modified object that is not a VLA (a
-- VLA's allocation declares it): one after the allocation of `a` is
-- refused; one for a VM pointer is accepted.
private def afterAlloc : Array Stmt → Array Stmt := fun ss =>
  ss.foldl (fun acc s => match s with
    | .vlaAlloc a .. => (acc.push s).push (.vmDecl a)
    | _ => acc.push s) #[]
#guard (elab? "int f(int n) { int a[n]; return 0; }").map (fun p => (vmOk p, vmOk (mapTop afterAlloc p))) ==
  some ((true, true), (false, false))
#guard (elab? "int f(int n) { int (*p)[n] = 0; return p == 0; }").any (fun p =>
    (toString (repr p.functions)).contains "Stmt.vmDecl \"p\"") &&
  vlaTyped? "int f(int n) { int (*p)[n] = 0; return p == 0; }" == some (false, true, true, true)

-- Typed negatives, each beside its accepted control: a declarator's
-- bound of an unpromoted type (`char`, C17 6.3.1.1p2); a stride of type
-- `int`, not `size_t`; an allocation at another alignment than its
-- object's; differing fixed dimensions in a parameter's two views
-- (6.7.6.3p15); and a `vlaExit` around a statement that is not a jump
-- (6.8.6).
private def lv (x : String) (q : QualType := intQ) : LocalVar :=
  { name := x, source := x, type := q, align := 8, loc := at_ "t.c" }
/-- `int f(void)` with `locals` (in the block list `xs`) and `body`. -/
private def vmFn (locals : Array LocalVar) (xs : Array String) (body : Array Stmt) : Program :=
  unit #[mkFn "f" "t.c" .external [] locals (.block xs (body.push (.ret (some i0))))]
private def c0 : Expr := .mk (.intConst 0) chQ .rvalue (at_ "t.c")
#guard vmOk (vmFn #[lv "b" ulQ] #["b"] #[.vlaBound "b" i0]) == (true, true)
#guard vmOk (vmFn #[lv "b" ulQ] #["b"] #[.vlaBound "b" c0]) == (false, false)
private def pAdd (sz : Expr) : Stmt := .expr (ex (.vmPtrAdd (rd "p" (ptrTo vlaN)) i0 sz false) (ptrTo vlaN))
#guard vmOk (vmFn #[lv "p" (ptrTo vlaN)] #["p"] #[pAdd (ulc 4)]) == (true, true)
#guard vmOk (vmFn #[lv "p" (ptrTo vlaN)] #["p"] #[pAdd i0]) == (false, false)
private def allocA (al : Nat) : Array Stmt := #[.vlaAlloc "a" (ulc 4) al, .vlaFree #["a"]]
#guard vmOk (vmFn #[{ lv "a" vlaN with align := 4 }] #[] (allocA 4)) == (true, true)
#guard vmOk (vmFn #[{ lv "a" vlaN with align := 4 }] #[] (allocA 8)) == (false, false)
private def rowsP : String := "int g(int n, int (*p)[n][2]) { return p[0][0][0]; }"
private def sigRow (k : Nat) : Program → Program := fun p =>
  { p with functions := p.functions.map fun f =>
      { f with type := .mk intQ [intQ, ptrTo (.mk (.array (arrOf intQ k) .unspecified) {} none)] false true } }
#guard (elab? rowsP).map (fun p => (vmOk (sigRow 2 p), vmOk (sigRow 3 p))) == some ((true, true), (false, false))
private def exitA (j : Stmt) : Array Stmt := #[.vlaAlloc "a" (ulc 4) 4, .vlaExit #["a"] j, .vlaFree #["a"]]
#guard vmOk (vmFn #[{ lv "a" vlaN with align := 4 }] #[] (exitA (.ret (some i0)))) == (true, true)
#guard vmOk (vmFn #[{ lv "a" vlaN with align := 4 }] #[] (exitA (.expr i0))) == (false, false)

/-- `e` reading `x` after `x`'s block has ended, and inside it. -/
private def outIn (e : Expr) : (Bool × Bool) × (Bool × Bool) :=
  (bothScoped (.block #["b"] #[.block #["x"] #[.expr i0], .expr e]),
   bothScoped (.block #["b"] #[.block #["x"] #[.expr e]]))

-- Each VLA node's operands are scoped, each position alone (the bound
-- `b` and the other operands in scope): `vlaBoundExpr`'s rest,
-- `vlaSizeof`'s size, and each operand of the VM pointer arithmetic.
private def xLv : Expr := .mk (.var (.local "x")) intQ .lvalue (at_ "t.c")
private def bLv : Expr := .mk (.var (.local "b")) intQ .lvalue (at_ "t.c")
private def scopedNodes : List ExprNode :=
  [.vlaBoundExpr "b" i0 (rd "x"), .vlaSizeof intQ (rd "x"),
   .vmPtrAdd (rd "x") i0 i0 false, .vmPtrAdd i0 (rd "x") i0 false, .vmPtrAdd i0 i0 (rd "x") false,
   .vmPtrDiff (rd "x") i0 i0, .vmPtrDiff i0 (rd "x") i0, .vmPtrDiff i0 i0 (rd "x"),
   .vmPtrCompoundAssign xLv i0 i0 false, .vmPtrCompoundAssign bLv (rd "x") i0 false,
   .vmPtrCompoundAssign bLv i0 (rd "x") false,
   .vmPtrIncDec false true xLv i0, .vmPtrIncDec false true bLv (rd "x")]
#guard scopedNodes.all fun n => outIn (ex n intQ) == ((false, false), (true, true))

-- Each VLA statement's names are scoped, alone: an expired local in a
-- `vlaBound` operand, in a `vlaAlloc` size, or in a `vlaExit`'s return;
-- a `vmDecl` of an expired local; and a `vlaExit` freeing an array not
-- allocated. Each beside its control.
private def outInS (s : Array Stmt) : (Bool × Bool) × (Bool × Bool) :=
  (bothScoped (.block #["b"] (#[.block #["x"] #[.expr i0]] ++ s)), bothScoped (.block #["b"] #[.block #["x"] s]))
#guard outInS #[.vlaBound "b" (rd "x")] == ((false, false), (true, true))
#guard outInS #[.vlaAlloc "a" (rd "x") 4, .vlaFree #["a"]] == ((false, false), (true, true))
#guard outInS #[.vmDecl "x"] == ((false, false), (true, true))
#guard outInS #[.vlaAlloc "a" i0 4, .vlaExit #["a"] (.ret (some (rd "x"))), .vlaFree #["a"]] ==
  ((false, false), (true, true))
#guard bothScoped (.block #[] #[.vlaExit #["a"] (.ret (some i0))]) == (false, false)
#guard bothScoped (.block #[] #[.vlaAlloc "a" i0 4, .vlaExit #["a"] (.ret (some i0)), .vlaFree #["a"]]) == (true, true)

/-! #### Round 2 of the review (#1100) -/

-- The holdback covers a fixed array of VM pointers (C17 6.7.6p3), at any
-- depth: the local `int (*p[1])[n]` and the lifted global of `static int
-- (*p[2])[n][n]` (`[*][*]` rows) are `slice.vla`, each on its own
-- refusal; a fixed array of pointers to incomplete rows is not
-- (`int (*[2])[]`, `slice.type`: only a marker makes it a lifted view).
#guard [false, true].all fun fl =>
  idsWith? fl "int f(int n) { int (*p[1])[n]; return 0; }" "'p' in 'f'" == some ["slice.vla"] &&
  idsWith? fl "int f(int n) { static int (*p[2])[n][n]; return 0; }" "the global 'p'" == some ["slice.vla"]
#guard QualType.vmHeld #[] (arrOf (ptrTo vlaN) 2) && QualType.vmHeld #[] (arrOf (arrOf (ptrTo vlaStar) 2) 3) &&
  !QualType.vmHeld #[] (arrOf (ptrTo (incomplete intQ)) 2) && !QualType.vmHeld #[] (arrOf (ptrTo vlaN) 0) &&
  !QualType.vmHeld #[] (arrOf iptrQ 2)
#guard [false, true].all fun fl => idsOf (checkObjTy #[] (at_ "t.c") "x" (arrOf (ptrTo vlaN) 2) fl).rejections == ["slice.vla"] &&
  idsOf (checkObjTy #[] (at_ "t.c") "x" (arrOf aupQ 2) fl).rejections == ["slice.type"]
-- An ordinary pointer is not held back.
#guard !QualType.vmHeld #[] (ptrTo intQ)

-- The qualifiers at each branch of the projections: a fixed outer
-- dimension of `vmElem?` and `vlaArr?`, the pointer and the incomplete
-- array of `liftedSlice?`, and `liftedObject?`'s fixed array; each
-- `volatile` or aligned, beside its unqualified control.
#guard [volQ, alQ].all fun q =>
  QualType.vmSlice? #[] (ptrTo (arrOf vlaN 2 q)) == none &&
  QualType.vlaObject? #[] (arrOf vlaN 2 q) == none &&
  QualType.liftedSlice? #[] (.mk (.pointer (incomplete intQ)) q none) == none &&
  QualType.liftedSlice? #[] (ptrTo (.mk (.array intQ .incomplete) q none)) == none &&
  QualType.liftedObject? #[] (arrOf aupQ 2 q) == none
#guard QualType.vmSlice? #[] (ptrTo (arrOf vlaN 2)) == some (.ptr (.arr (.vla (.int .int)) 2)) &&
  QualType.vlaObject? #[] (arrOf vlaN 2) == some (.arr (.vla (.int .int)) 2) &&
  QualType.liftedSlice? #[] aupQ == some (.ptr (.vla (.int .int))) &&
  QualType.liftedObject? #[] (arrOf aupQ 2) == some (.ptr (.vla (.int .int)), 2)

-- The marker's backing global (`vmBacks`): its type is the marker's,
-- constructor by constructor, the variable dimensions erased, and it is
-- a definition. From `static int (*p)[n];` (the global `int (*)[]`):
-- a scalar marker against a one-element array, the reverse, a `const`
-- element in the backing type only, and a declaration with no
-- initialiser are each refused, in both float modes; the original, and
-- the `Row *`, `[*][*]` and `int (*p[2])[n]` forms, are accepted.
private def ptrStatic : String := "int f(int n) { static int (*p)[n]; return 0; }"
private def mapMarker (h : QualType → QualType) : Array Stmt → Array Stmt :=
  Array.map fun
    | .vmStatic g t => .vmStatic g (h t)
    | s => s
private def mapGlobal (h : GlobalVar → GlobalVar) (p : Program) : Program :=
  { p with globals := p.globals.map h }
private def cIntQ : QualType := .mk (.int .int) { const := true } none
#guard (elab? ptrStatic).map (fun p => (p.globals.map (·.type), vmOk p)) == some (#[aupQ], true, true)
#guard (elab? ptrStatic).map (fun p => vmOk (mapGlobal (fun v => { v with type := arrOf v.type 1 }) p)) ==
  some (false, false)
#guard (elab? ptrStatic).map (fun p => vmOk (mapTop (mapMarker (arrOf · 1)) p)) == some (false, false)
#guard (elab? ptrStatic).map (fun p => vmOk (mapTop (mapMarker (arrOf · 1))
  (mapGlobal (fun v => { v with type := arrOf v.type 1 }) p))) == some (true, true)
#guard (elab? ptrStatic).map (fun p => vmOk (mapGlobal ({ · with type := ptrTo (incomplete cIntQ) }) p)) ==
  some (false, false)
#guard (elab? ptrStatic).map (fun p => vmOk (mapGlobal ({ · with status := .declaration, init := none }) p)) ==
  some (false, false)
#guard [rowStatic, "int f(int n) { static int (*p)[n][n]; return 0; }",
  "int f(int n) { static int (*p[2])[n]; return 0; }"].all fun src =>
  (elab? src).map (fun p => (hasMarker p, vmOk p)) == some (true, true, true)
-- The marker's symbol selects the global: retargeted to `f`, with the
-- backing global kept, it is refused.
#guard (elab? rowStatic).map (fun p => vmOk (mapTop (setMarker (some "f") none) p)) == some (false, false)
-- A marker declares a variably modified object: an ordinary pointer
-- marker with a matching ordinary backing global is refused, and so is a
-- `vmDecl` of an ordinary local; a VM pointer's is accepted.
#guard (elab? rowStatic).map (fun p =>
  vmOk (mapGlobal ({ · with type := iptrQ }) (mapTop (setMarker none (some iptrQ)) p))) == some (false, false)
#guard vmOk (vmFn #[lv "x"] #["x"] #[.vmDecl "x"]) == (false, false)
#guard vmOk (vmFn #[lv "p" (ptrTo vlaN)] #["p"] #[.vmDecl "p"]) == (true, true)

-- Each `size_t` and promotion check, refusing the one type changed in an
-- accepted control: the binder of `vlaBound` and of `vlaBoundExpr`
-- (`int`, not `size_t`), `vlaBoundExpr`'s bound (`char`, unpromoted),
-- `vlaSizeof`'s size and its type, an allocation's size, and the strides
-- of `vmPtrDiff`, `vmPtrCompoundAssign` and `vmPtrIncDec` (`int`).
private def vpq : QualType := ptrTo vlaN
private def pL : Expr := .mk (.var (.local "p")) vpq .lvalue (at_ "t.c")
private def withP' (e : Expr) : Program := vmFn #[lv "p" vpq] #["p"] #[.expr e]
#guard vmOk (vmFn #[lv "b" ulQ] #["b"] #[.vlaBound "b" i0]) == (true, true)
#guard vmOk (vmFn #[lv "b" intQ] #["b"] #[.vlaBound "b" i0]) == (false, false)
#guard vmOk (vmFn #[lv "b" ulQ] #["b"] #[.expr (ex (.vlaBoundExpr "b" i0 i0) intQ)]) == (true, true)
#guard vmOk (vmFn #[lv "b" intQ] #["b"] #[.expr (ex (.vlaBoundExpr "b" i0 i0) intQ)]) == (false, false)
#guard vmOk (vmFn #[lv "b" ulQ] #["b"] #[.expr (ex (.vlaBoundExpr "b" c0 i0) intQ)]) == (false, false)
#guard vmOk (vmFn #[] #[] #[.expr (ex (.vlaSizeof intQ (ulc 4)) ulQ)]) == (true, true)
#guard vmOk (vmFn #[] #[] #[.expr (ex (.vlaSizeof intQ i0) ulQ)]) == (false, false)
#guard vmOk (vmFn #[] #[] #[.expr (ex (.vlaSizeof intQ (ulc 4)) intQ)]) == (false, false)
#guard vmOk (vmFn #[{ lv "a" vlaN with align := 4 }] #[] #[.vlaAlloc "a" i0 4, .vlaFree #["a"]]) == (false, false)
#guard vmOk (withP' (ex (.vmPtrDiff (rd "p" vpq) (rd "p" vpq) (ulc 4)) longQ)) == (true, true)
#guard vmOk (withP' (ex (.vmPtrDiff (rd "p" vpq) (rd "p" vpq) i0) longQ)) == (false, false)
#guard vmOk (withP' (ex (.vmPtrCompoundAssign pL i0 (ulc 4) false) vpq)) == (true, true)
#guard vmOk (withP' (ex (.vmPtrCompoundAssign pL i0 i0 false) vpq)) == (false, false)
#guard vmOk (withP' (ex (.vmPtrIncDec false true pL (ulc 4)) vpq)) == (true, true)
#guard vmOk (withP' (ex (.vmPtrIncDec false true pL i0) vpq)) == (false, false)

/-! #### Round 3 of the review (#1100) -/

/-- The type of the unit's first `vmStatic` marker. -/
private def markerTy? (p : Program) : Option QualType :=
  p.functions.toList.findSome? fun f => f.body.bind fun b => match b.body with
    | .block _ ss => ss.toList.findSome? fun s => match s with
      | .vmStatic _ t => some t
      | _ => none
    | _ => none
/-- The pointer `T (*)[x]` with its row's dimension erased to `[*]`. -/
private def eraseOuter : QualType → QualType
  | .mk (.pointer (.mk (.array e _) q w)) pq pw => .mk (.pointer (.mk (.array e .unspecified) q w)) pq pw
  | t => t
-- A backing global never keeps a block's bound (C17 6.7.6.2p2): its type
-- the marker's, unerased, is refused, and so is `int (*)[*][n]`, an
-- erased row of an unerased one.
#guard (elab? ptrStatic).map (fun p => (markerTy? p).map fun t => vmOk (mapGlobal ({ · with type := t }) p)) ==
  some (some (false, false))
private def rows2 : String := "int f(int n) { static int (*p)[n][n]; return 0; }"
#guard (elab? rows2).map (fun p => (markerTy? p).map fun t =>
  (vmOk (mapGlobal ({ · with type := eraseOuter t }) p), vmOk p)) == some (some ((false, false), (true, true)))

-- The backing global's type, at each level: a fixed length `[2]`
-- rewritten to `[3]` in the backing type only, and a qualifier on the
-- backing pointer, on its fixed array or on its erased row only, are each
-- refused.
private def ptrs2 : String := "int f(int n) { static int (*p[2])[n]; return 0; }"
private def cq : Quals := { const := true }
private def withQ (q : Quals) : QualType → QualType
  | .mk t _ w => .mk t q w
private def len3 : QualType → QualType
  | .mk (.array e (.fixed _)) q w => .mk (.array e (.fixed 3)) q w
  | t => t
#guard (elab? ptrs2).map (fun p => (vmOk (mapGlobal (fun v => { v with type := len3 v.type }) p),
  vmOk (mapGlobal (fun v => { v with type := withQ cq v.type }) p))) == some ((false, false), (false, false))
#guard (elab? ptrStatic).map (fun p => (vmOk (mapGlobal ({ · with type := withQ cq aupQ }) p),
  vmOk (mapGlobal ({ · with type := ptrTo (.mk (.array intQ .incomplete) cq none) }) p))) ==
  some ((false, false), (false, false))

-- A type name's bound has the value of the expression that uses the type
-- (`vlaBoundExpr`'s `rest`): around the assignment of a structure, of the
-- structure's type it is accepted, of type `long double` refused, in both
-- float modes.
private def sAssign : String := "struct S { int x; }; void f(void) { struct S a, b; a = b; }"
/-- Each expression statement of the body wrapped in a `vlaBoundExpr`
setting the `size_t` object `w`, of type `ty e`. -/
private def wrapBound (ty : Expr → QualType) (p : Program) : Program :=
  { p with functions := p.functions.map fun f => { f with body := f.body.map fun b =>
      { b with locals := b.locals.push (lv "w" ulQ), body := match b.body with
        | .block xs ss => .block (xs.push "w") (ss.map fun
            | .expr e => .expr (ex (.vlaBoundExpr "w" i0 e) (ty e))
            | s => s)
        | s => s } } }
#guard (elab? sAssign).map (fun p => (vmOk (wrapBound (·.ty) p), vmOk (wrapBound (fun _ => ldQ) p))) ==
  some ((true, true), (false, false))

-- Each VLA constructor of `Typed`, directly, refused without `vla` and
-- accepted with it, in both float modes: the expression nodes, and the
-- statements (the marker `vmStatic` in the unit of `static int (*p)[n];`).
private def vlaX (P : Program) : VerifiedCC.Frontend.Typed.Ctx :=
  { P, vars := [lv "b" ulQ, lv "p" vpq, { lv "a" vlaN with align := 4 }] }
private def vlaNodes : List Expr :=
  [ex (.vlaSizeof intQ (ulc 4)) ulQ, ex (.vlaBoundExpr "b" i0 i0) intQ,
   ex (.vmPtrAdd (rd "p" vpq) i0 (ulc 4) false) vpq, ex (.vmPtrDiff (rd "p" vpq) (rd "p" vpq) (ulc 4)) longQ,
   ex (.vmPtrCompoundAssign pL i0 (ulc 4) false) vpq, ex (.vmPtrIncDec false true pL (ulc 4)) vpq]
#guard [false, true].all fun fl => vlaNodes.all fun e =>
  (VerifiedCC.Frontend.Typed.expr (vlaX (unit #[])) e fl false,
   VerifiedCC.Frontend.Typed.expr (vlaX (unit #[])) e fl true) == (false, true)
private def vlaStmts : List Stmt :=
  [.vlaBound "b" i0, .vlaAlloc "a" (ulc 4) 4, .vlaFree #["a"], .vlaExit #["a"] (.ret (some i0)), .vmDecl "p"]
#guard [false, true].all fun fl => vlaStmts.all fun s =>
  (VerifiedCC.Frontend.Typed.stmt (vlaX (unit #[])) intQ s fl false,
   VerifiedCC.Frontend.Typed.stmt (vlaX (unit #[])) intQ s fl true) == (false, true)
-- A bound's object (`vlaBound`'s target, and a type name's
-- `vlaBoundExpr`'s) of `size_t` at a noncanonical alignment (other than
-- its access's 8) is refused (`Typed.boundObjOk`), as is one of `int` at
-- `int`'s own canonical 4 (so the type check alone decides); the `size_t`
-- control at 8 is accepted. (Fresh frontend bound objects are at 8.)
private def vlaXb (q : QualType) (al : Nat) : VerifiedCC.Frontend.Typed.Ctx :=
  { P := unit #[], vars := [{ lv "b" q with align := al }] }
private def vlaBe : Expr := ex (.vlaBoundExpr "b" i0 i0) intQ
theorem vla_bound_obj_misaligned_refused :
    ([false, true].all fun fl => [1, 2, 4, 16].all fun al =>
      !VerifiedCC.Frontend.Typed.stmt (vlaXb ulQ al) intQ (.vlaBound "b" i0) fl true) = true := by
  decide +kernel
theorem vla_bound_expr_obj_misaligned_refused :
    ([false, true].all fun fl => [1, 2, 4, 16].all fun al =>
      !VerifiedCC.Frontend.Typed.expr (vlaXb ulQ al) vlaBe fl true) = true := by
  decide +kernel
theorem vla_bound_obj_accepted :
    ([false, true].all fun fl =>
      VerifiedCC.Frontend.Typed.stmt (vlaXb ulQ 8) intQ (.vlaBound "b" i0) fl true &&
        !VerifiedCC.Frontend.Typed.stmt (vlaXb intQ 4) intQ (.vlaBound "b" i0) fl true &&
        VerifiedCC.Frontend.Typed.expr (vlaXb ulQ 8) vlaBe fl true &&
        !VerifiedCC.Frontend.Typed.expr (vlaXb intQ 4) vlaBe fl true) = true := by
  decide +kernel
-- The same through the whole-unit check (`Typed.checkAt`): a `size_t`
-- bound object at 4 (an alignment the function's locals check admits) is
-- refused for both setter forms; at 8 it is accepted.
private def bObj (al : Nat) (s : Stmt) : Program :=
  vmFn #[{ lv "b" ulQ with align := al }] #["b"] #[s]
#guard [8, 4].map (fun al => vmOk (bObj al (.vlaBound "b" i0))) == [(true, true), (false, false)]
#guard [8, 4].map (fun al => vmOk (bObj al (.expr vlaBe))) == [(true, true), (false, false)]
#guard (elab? ptrStatic).any fun p => (markerTy? p).any fun t => p.globals.toList.any fun g =>
  [false, true].all fun fl =>
    (VerifiedCC.Frontend.Typed.stmt (vlaX p) intQ (.vmStatic g.symbol t) fl false,
     VerifiedCC.Frontend.Typed.stmt (vlaX p) intQ (.vmStatic g.symbol t) fl true) == (false, true)

/-! #### Round 4 of the review (#1100) -/

-- `vlaBoundExpr`'s value, each alternative alone: `void` around `void`
-- is accepted; an `unsigned int` result around an `int` rest, and a
-- `float` result around a `double` rest, are refused (the `double`
-- control is accepted with floats only).
private def bExpr (rest : Expr) (ty : QualType) : Program :=
  vmFn #[lv "b" ulQ] #["b"] #[.expr (ex (.vlaBoundExpr "b" i0 rest) ty)]
private def oneD' : Expr := ex (.floatConst (.binary64 0x3FF0000000000000)) dblQ
#guard vmOk (bExpr (toVoid i0) voidQ) == (true, true)
#guard vmOk (bExpr i0 uQ) == (false, false)
#guard vmOk (bExpr oneD' dblQ) == (true, false)
#guard vmOk (bExpr oneD' fltQ) == (false, false)

-- The two views of a VM parameter agree in their fixed dimensions
-- (C17 6.7.6.2p6, 6.7.6.3p15): an argument `int (*)[n][2]` for a
-- parameter `int (*)[*][3]` is refused by `argList`, for `int (*)[*][2]`
-- accepted.
private def rowsOf (k : Nat) (len : ArrayLen) : QualType := ptrTo (.mk (.array (arrOf intQ k) len) {} none)
private def vmX : VerifiedCC.Frontend.Typed.Ctx :=
  { P := unit #[], vars := [lv "q" (rowsOf 2 (.variable "b")), lv "r" (rowsOf 3 (.variable "b"))] }
#guard [false, true].all fun fl =>
  VerifiedCC.Frontend.Typed.argList vmX [rd "q" (rowsOf 2 (.variable "b"))] [rowsOf 3 .unspecified] fl true == false &&
  VerifiedCC.Frontend.Typed.argList vmX [rd "q" (rowsOf 2 (.variable "b"))] [rowsOf 2 .unspecified] fl true
-- A VM pointer stored with another fixed inner dimension is refused, by
-- an initialiser (`initStep`) and by an assignment; and so is an
-- assignment whose type alone differs (C17 6.5.16p3, 6.5.16.1p1, 6.7.9p11).
private def rLv : Expr := .mk (.var (.local "r")) (rowsOf 3 (.variable "b")) .lvalue (at_ "t.c")
#guard [false, true].all fun fl =>
  VerifiedCC.Frontend.Typed.initStep vmX (rowsOf 3 (.variable "b")) (.store #[] (rd "q" (rowsOf 2 (.variable "b")))) fl true ==
    false &&
  VerifiedCC.Frontend.Typed.initStep vmX (rowsOf 3 (.variable "b")) (.store #[] (rd "r" (rowsOf 3 (.variable "b")))) fl true
#guard [false, true].all fun fl =>
  VerifiedCC.Frontend.Typed.expr vmX (ex (.assign rLv (rd "q" (rowsOf 2 (.variable "b")))) (rowsOf 3 (.variable "b"))) fl true ==
    false &&
  VerifiedCC.Frontend.Typed.expr vmX (ex (.assign rLv (rd "r" (rowsOf 3 (.variable "b")))) (rowsOf 2 (.variable "b"))) fl true ==
    false &&
  VerifiedCC.Frontend.Typed.expr vmX (ex (.assign rLv (rd "r" (rowsOf 3 (.variable "b")))) (rowsOf 3 (.variable "b"))) fl true

-- An ordinary object `x` (an `int`, of alignment 4) in a VLA position:
-- allocated, freed or freed by a jump, each refused, the size, the
-- alignment and the jump otherwise valid; the VLA `a` is accepted.
#guard vmOk (vmFn #[{ lv "x" with align := 4 }] #["x"] #[.vlaAlloc "x" (ulc 4) 4]) == (false, false)
#guard vmOk (vmFn #[{ lv "x" with align := 4 }] #["x"] #[.vlaFree #["x"]]) == (false, false)
#guard vmOk (vmFn #[{ lv "x" with align := 4 }] #["x"] #[.vlaExit #["x"] (.ret (some i0))]) == (false, false)
#guard vmOk (vmFn #[{ lv "a" vlaN with align := 4 }] #[] #[.vlaAlloc "a" (ulc 4) 4, .vlaFree #["a"]]) == (true, true)

-- A VLA is declared by its allocation, in no block's list (C17 6.2.4p6,
-- p7): `a` added to the block's list of the pinned example is refused.
private def pinned : String := "int f(int n) { int a[n]; a[0] = 1; return a[0]; }"
private def listA (p : Program) : Program :=
  { p with functions := p.functions.map fun f => { f with body := f.body.map fun b =>
      { b with body := match b.body with | .block xs ss => .block (xs.push "a") ss | s => s } } }
#guard (elab? pinned).map (fun p => (vmOk p, vmOk (listA p))) == some ((true, true), (false, false))

-- A VLA allocated and freed in a child block is out of scope in its
-- parent (C17 6.2.1p4, 6.2.4p7); inside the child it is not.
#guard bothScoped (.block #[] #[.block #[] #[.vlaAlloc "a" i0 4, .vlaFree #["a"]], .expr (rd "a")]) == (false, false)
#guard bothScoped (.block #[] #[.block #[] #[.vlaAlloc "a" i0 4, .expr (rd "a"), .vlaFree #["a"]]]) == (true, true)

/-! `__builtin_alloca` on a hand-built AST that no frontend profile has
seen (milestone 9, 7c-1): the semantics has rules for the plain node
(`C.IsAlloca`, `C.Step.alloca`), but until 7c admits it the intake
refuses it and its aligned forms, at the node's position
(`slice.builtin`), and `Typed` has no case for it, so no unit holding it
reaches the lowering (`Compile.sourceCheck`). -/

private def ulongQ : QualType := .mk (.int .ulong) {} none
private def voidPtrQ : QualType := .mk (.pointer (.mk .void {} none)) {} none
private def allocaLoc : SrcPos := { file := "t.c", line := 7, col := 3 }

/-- `__builtin_alloca(8);` (or an aligned form, `b`) as a statement. -/
private def allocaUnit (b : Builtin) : Program :=
  inBody #[.expr (.mk (.builtin b #[.mk (.intConst 8) ulongQ .rvalue (at_ "t.c")] (Builtin.defaultName b) false)
    voidPtrQ .rvalue allocaLoc)]

theorem alloca_node_refused :
    ((check (allocaUnit (.alloca none none))).toList.map fun r => (r.id, r.loc),
      idsOf (check (allocaUnit (.alloca (some 128) none))),
      idsOf (check (allocaUnit (.alloca (some 128) (some 64)))),
      VerifiedCC.Frontend.Typed.check (allocaUnit (.alloca none none))) =
    ([("slice.builtin", some allocaLoc)], ["slice.builtin"], ["slice.builtin"], false) := by
  decide +kernel

/-! ### #1034: refusals name what they refuse

A pointer conversion whose chain start and destination differ only in
what `Slice.sameButQuals` drops (qualifiers and the GNU alignment), one
of them outside the slice, is no longer taken as type-changing by
`startsTC` (`tcIn` still judges each intermediate conversion of the
chain on its own), so it is no longer also refused as `slice.pun`, and
the unit is still refused, by the type checks (and,
where they apply, the conversion check): the set of refused units is
unchanged. A byte member access through a conversion
that changes the structure type is still `slice.pun`, and an admitted
qualifier-only one (`const`) stays in. -/

private def pairs? (src : String) : Option (List (String × String)) :=
  (elab? src).map fun p => (check p).toList.map fun r => (r.id, r.message)

private def puns : String := "struct S { char c; int i; }; struct S s; "

#guard (ids? (puns ++ "int f(void) { return ((const volatile struct S *)&s)->c; }")).map
    (fun l => (l.contains "slice.pun", !l.isEmpty, l.all (· ∈ ["slice.type", "slice.volatile"]))) == some (false, true, true)
#guard ids? (puns ++ "int f(void) { return ((const struct S *)&s)->c; }") == some []
-- (Since #599's C2 a member path the semantics recognises is in,
-- `Slice.memberPun`, so these use a call's result, which it does not;
-- since the `slice.pun` read lift a read in place through one is in too, so the
-- refused forms are stores.)
#guard ids? (puns ++ "struct S *h(void); struct T { char d; int j; }; int f(void) { return ((struct T *)h())->d; }") ==
  some []
#guard ids? (puns ++ "struct S *h(void); struct T { char d; int j; }; void f(void) { ((struct T *)h())->d = 1; }") ==
  some ["slice.pun"]
-- The original forms: `((struct T *)&s)->d` is in (the read steps and keeps
-- its flag, `SemTestsMemberRepr.pun1034_load_steps`, `pun1034_repr`); the
-- two volatile ones are refused by the type checks alone.
#guard ids? (puns ++ "struct T { char d; int j; }; int f(void) { return ((struct T *)&s)->d; }") == some []
#guard (ids? (puns ++ "struct T { char d; int j; }; struct T t; int f(void) { return ((volatile struct S *)&t)->c; }")).map
    (fun l => (l.contains "slice.pun", !l.isEmpty, l.all (· ∈ ["slice.type", "slice.volatile"]))) == some (false, true, true)
#guard (ids? (puns ++ "int f(void) { return ((const volatile struct S *)(char *)&s)->c; }")).map
    (fun l => (l.contains "slice.pun", !l.isEmpty, l.all (· ∈ ["slice.type", "slice.volatile"]))) == some (false, true, true)
#guard (ids? "int f(void) { double x = 1; return *(const volatile double *)&x > 0.0; }").map
    (fun l => (l.contains "slice.pun", !l.isEmpty, l.all (· ∈ ["slice.type", "slice.volatile"]))) == some (false, true, true)
#guard (ids? "int f(void) { double x = 1; return ((const volatile double *)&x)[0] > 0.0; }").map
    (fun l => (l.contains "slice.pun", !l.isEmpty)) == some (false, true)

-- A pair of types the same but for qualifiers at every depth, and two
-- that differ.
#guard sameButQuals (.pointer (.mk (.float .double) {} none))
  (.pointer (.mk (.float .double) { const := true, volatile := true } none))
#guard !sameButQuals (.pointer (.mk (.float .double) {} none)) (.pointer (.mk (.float .float) {} none))
#guard !sameButQuals (.pointer (.mk (.array (.mk (.float .double) {} none) (.fixed 2)) {} none))
  (.pointer (.mk (.array (.mk (.float .double) {} none) (.fixed 3)) {} none))

-- A refused operation names the type it is computed in: a compound
-- assignment in `long double` (besides the type checks' refusals).
#guard (pairs? "int f(long double x) { int y = 1; return y += x; }").map
    (·.contains ("slice.expr", "a compound assignment computed in type 'long double', outside integer arithmetic and floating + - * /")) ==
  some true
-- An integer kind outside the slice is named by its type.
#guard (pairs? "int f(int x) { int y = 1; return y += (__int128)x; }").map
    (·.contains ("slice.expr", "a compound assignment computed in type '__int128', outside integer arithmetic and floating + - * /")) ==
  some true

-- An access through a conversion of an in-slice object's address to a
-- pointer to volatile is in (#1190 (a)); through a nested volatile one it
-- keeps its type check's refusal (and, since c-2c, a designator of a
-- volatile pointer, which is outside the slice's volatile objects,
-- `Slice.volObjTy`, its `slice.volatile`); and between types of the slice
-- `identityConv` alone decides (`startsTC`), so the const forms stay in.
#guard ids? "int f(void) { int x = 1; return *(volatile int *)&x; }" == some []
#guard ids? "int f(void) { int x = 1; int *p = &x; return **(int *volatile *)&p; }" == some ["slice.volatile", "slice.type"]
#guard ids? "int f(void) { int x = 1; int *p = &x; return **(int *const *)&p + **(const int *const *)&p; }" == some []

-- A conversion that changes only a GNU alignment (an aligned typedef of
-- the structure), either way, is refused by the type checks (and the
-- conversion check), not as `slice.pun`.
private def alignedS : String :=
  "typedef struct S { char c; int i; } S; typedef S SA __attribute__((aligned(16))); "
#guard (ids? (alignedS ++ "S s; int f(void) { return ((SA *)&s)->c; }")).map
    (fun l => (l.contains "slice.pun", !l.isEmpty, l.all (· == "slice.type"))) == some (false, true, true)
#guard (ids? (alignedS ++ "SA t; int f(void) { return ((S *)&t)->c; }")).map
    (fun l => (l.contains "slice.pun", l.contains "slice.type", l.contains "slice.conv",
      l.all (fun i => i == "slice.type" || i == "slice.conv"))) ==
  some (false, true, true, true)

-- `sameButQuals` compares array elements as well as bounds, and ignores
-- typedef names below the pointers and arrays (`CType.same`): two
-- function types whose parameter is `int` written as `I` and as `int`.
#guard sameButQuals (.pointer (.mk (.function (.mk intQ [.mk (.int .int) {} (some "I")] false true)) {} none))
  (.pointer (.mk (.function (.mk intQ [intQ] false true)) {} none))
#guard !sameButQuals (.pointer (.mk (.function (.mk intQ [intQ] false true)) {} none))
  (.pointer (.mk (.function (.mk intQ [intQ, intQ] false true)) {} none))
private def dQ (q : Quals := {}) : QualType := .mk (.float .double) q none
#guard sameButQuals (.array (.mk (.pointer (dQ)) {} none) (.fixed 2))
  (.array (.mk (.pointer (dQ { volatile := true })) { const := true } none) (.fixed 2))
#guard !sameButQuals (.array (dQ) (.fixed 2)) (.array (.mk (.float .float) {} none) (.fixed 2))
#guard !sameButQuals (.array (.mk (.pointer (dQ)) {} none) (.fixed 2)) (.array (.mk (.pointer intQ) {} none) (.fixed 2))

-- `startsTC` itself: a qualifier-only conversion from an in-slice
-- `int *` to `const int *` is not type-changing (`identityConv`), nor
-- one to `const volatile double *` from `double *` (outside the slice,
-- `sameButQuals`); one from `int *` to `double *` is.
private def dpQ (q : Quals := {}) : QualType := .mk (.pointer (dQ q)) {} none
#guard !startsTC #[] cipQ (ex (.var (.local "p")) ipQ)
#guard !startsTC #[] (dpQ { const := true, volatile := true }) (ex (.var (.local "p")) (dpQ))
#guard startsTC #[] (dpQ) (ex (.var (.local "p")) ipQ)

-- A complex compound assignment names its complex computation type,
-- though the frontend converts the left operand to `double`.
#guard (pairs? "int f(void) { double _Complex z = 1.0; int x = 1; return x += z; }").map
    (·.contains ("slice.expr", "a compound assignment computed in type 'double _Complex', outside integer arithmetic and floating + - * /")) ==
  some true

-- A member access through a conversion to a pointer to a volatile
-- structure is refused as an operand with a volatile part
-- (`slice.volatile`, `ExprNode.volForbidden?`) before the conversion is
-- judged a pun.
#guard ids? (puns ++ "struct T { char d; int j; }; struct T *h(void); int f(void) { return ((volatile struct S *)h())->c; }") ==
  some ["slice.volatile"]
-- Its non-volatile twin, an endpoint outside the slice by a GNU aligned
-- typedef: a genuinely type-changing conversion with an endpoint outside
-- the slice is still `slice.pun` (stored through), beside the type checks' refusals.
#guard (ids? (puns ++ "struct T { char d; int j; }; struct T *h(void); typedef struct S __attribute__((aligned(16))) AS; void f(void) { ((AS *)h())->c = 1; }")).map
    (fun l => (l.contains "slice.pun", l.contains "slice.type")) == some (true, true)

-- The array shapes the tracker credits to aggregates (#1034), with the
-- types the tracker reads: an incomplete or zero-length array of pointers
-- to double is refused, one of a positive length is in; initialising a
-- subobject pointing to an incomplete or zero-length array of double is
-- refused, and one pointing to an array of one is in.
#guard (pairs? "double **f(double *(*q)[]) { return *q; }").map
    (·.any fun (i, m) => i == "slice.type" && (m.splitOn "has type 'pointer to array of pointer to double'").length == 2) == some true
#guard ids? "double **f(double *(*q)[1]) { return *q; }" == some []
#guard (pairs? "double *a[0]; double **f(void) { return a; }").map
    (·.any fun (i, m) => i == "slice.type" && (m.splitOn "has type 'array of pointer to double'").length == 2) == some true
#guard ids? "double *a[1]; double **f(void) { return a; }" == some []
#guard (pairs? "int f(void) { struct S { double (*p)[]; } s = {0}; return s.p == 0; }").map
    (·.contains ("slice.init", "an initialiser of a subobject of type 'pointer to array of double' is outside the slice")) == some true
#guard (pairs? "int f(void) { struct S { double (*p)[0]; } s = {0}; return s.p == 0; }").map
    (·.contains ("slice.init", "an initialiser of a subobject of type 'pointer to array of double' is outside the slice")) == some true
#guard ids? "int f(void) { struct S { double (*p)[1]; } s = {0}; return s.p == 0; }" == some []

-- A member access through a conversion to a pointer to a volatile
-- structure, through a `void *` or a `char *` hop: refused as an operand
-- with a volatile part (`slice.volatile`) before any pun is judged.
#guard ids? (puns ++ "int f(void) { return ((const volatile struct S *)(void *)&s)->c; }") == some ["slice.volatile"]
#guard ids? (puns ++ "struct S *h(void); int f(void) { return ((const volatile struct S *)(char *)h())->c; }") ==
  some ["slice.volatile"]
-- Their non-volatile twins (an aligned-typedef endpoint): the chain is
-- followed through a `void *` hop (no `slice.pun`), while an intermediate
-- conversion to `char *` is judged on its own (`slice.pun`, for a
-- store); both units are refused by the type checks.
#guard (ids? (puns ++ "typedef struct S __attribute__((aligned(16))) AS; int f(void) { return ((AS *)(void *)&s)->c; }")).map
    (fun l => (l.contains "slice.pun", l.contains "slice.type")) == some (false, true)
#guard (ids? (puns ++ "typedef struct S __attribute__((aligned(16))) AS; struct S *h(void); void f(void) { ((AS *)(char *)h())->c = 1; }")).map
    (fun l => (l.contains "slice.pun", l.contains "slice.type")) == some (true, true)

-- Below the pointer and array layers `CType.same` decides: qualifiers
-- inside a function's parameter, or inside an atomic type, still count.
private def cipQ' : QualType := .mk (.pointer (.mk (.int .int) { const := true } none)) {} none
#guard !sameButQuals (.pointer (.mk (.function (.mk intQ [ipQ] false true)) {} none))
  (.pointer (.mk (.function (.mk intQ [cipQ'] false true)) {} none))
#guard !sameButQuals (.pointer (.mk (.atomic (.pointer intQ) 8 8) {} none))
  (.pointer (.mk (.atomic (.pointer (.mk (.int .int) { volatile := true } none)) 8 8) {} none))

-- A bit-field's compound assignment and '++' name its type.
#guard (pairs? "int f(void) { struct S { unsigned long b:40; } s = {1}; s.b += 1; s.b++; return 0; }").map
    (fun l => (l.contains ("slice.expr", "a compound assignment computed in type 'unsigned 40-bit integer (of a bit-field)', outside integer arithmetic and floating + - * /"),
      l.contains ("slice.expr", "'++' or '--' computed in type 'unsigned 40-bit integer (of a bit-field)', outside integer and floating arithmetic"))) ==
  some (true, true)

/-! ### A null pointer that is no null pointer constant (#1121)

`(void *)(void *)0` is a null pointer but no null pointer constant (C17
6.3.2.3p3). Since pin bump 4 (#1168) the frontend types a conditional
with it as an operand as `void *` (6.5.15p6), where the earlier pin took
the other operand's type and so miscompiled pointer arithmetic on it.
Converted, it is admitted (a null pointer of the target type); pointer
arithmetic on such a conditional is arithmetic on a `void *`, a GNU
extension the slice refuses (`slice.expr`), in a function and in a
static initialiser alike. -/

/-- The messages of `check`, or `none` if elaboration failed. -/
private def nnMsgs? (src : String) : Option (List String) :=
  (elab? src).map fun p => (check p).toList.map (·.message)

private def nnHolds (m s : String) : Bool := (m.splitOn s).length > 1

-- Converted: initialised, assigned, as a conditional's arm, compared,
-- through a typedef of `void *`, of another integer constant expression,
-- as an argument and returned.
#guard ["int *p = (void *)(void *)0;", "int *p; p = (void *)(void *)0;",
    "int *p = c ? &x : (void *)(void *)0;", "if (&x == (void *)(void *)0) return 1;",
    "int *p = (VP)(VP)0;", "int *p = (void *)(void *)(1 - 1);", "h((void *)(void *)0);",
    "int *p = (int *)(VP)(VP)0 + 0;", "int *q = c ? &x : (VP)(VP)0;", "void *v = (void *)(void *)0;"].all
  fun b => nnMsgs? s!"typedef void *VP; int x; int a[4]; void h(int *q) \{ (void)q; } int g(int c) \{ {b} return 0; }" == some []
#guard nnMsgs? "int *r(void) { return (void *)(void *)0; }" == some []
-- Arithmetic on the conditional, which has type `void *`.
#guard (nnMsgs? "int a[4]; int g(int c) { char *r = (char *)((c ? a : (void *)(void *)0) + 1); return r != 0; }").map
  (fun ms => ms.any (nnHolds · "arithmetic on a 'void *'")) == some true
-- In a static initialiser, which the frontend folds: in each form of the
-- arithmetic, in a nested list and at a `static` local, refused alike.
#guard ["static char *r = (char *)((1 ? a : (void *)(void *)0) + 1);",
    "static char *r = (char *)(1 + (1 ? a : (void *)(void *)0));",
    "static char *r = (char *)((1 ? a + 2 : (void *)(void *)0) - 1);",
    "struct s { int k; char *r; }; static struct s t[1] = { { 0, (char *)((1 ? a : (void *)(void *)0) + 1) } };",
    "int g(void) { static char *r = (char *)((1 ? a : (void *)(void *)0) + 1); return r != 0; }"].all
  fun b => (nnMsgs? s!"int a[4]; {b}").map (fun ms => ms.any (nnHolds · "arithmetic on a 'void *'")) == some true
-- With a null pointer constant arm the conditional has the other
-- operand's type, and arithmetic on it, on a conditional of two pointers
-- and the conditional alone stay admitted.
#guard ["static char *r = (char *)((1 ? a : (void *)0) + 1);", "static int *p = (1 ? a : a) + 1;",
    "static int *p = 1 ? a : 0;", "static int *p = (void *)(void *)0;", "static int *p = 1 ? a : (void *)(void *)0;"].all
  fun b => nnMsgs? s!"int a[4]; {b}" == some []

/-! ### fn-ptr F3c: `float` and `double` in a function pointer's signature

A call through a pointer to a function with floating parameters and a
floating result is in the compiled language (`check`, floats on), and
outside the integer slice (`checkAt false`), whose calls pass and return
no floating value (`checkCallee`, `checkFunType`). A call through such a
pointer passes at most eight SSE arguments (`Slice.maxSseArgs`), refused
by the call's own check as by `Bounds`. -/
#guard ids? "float (*bf)(float); static float same(float x) { return x; } int h(void) { bf = same; return (int)bf(2.5f); }" == some []
#guard ids? "typedef double (*F)(double, int); double h(F f) { return f(1.5, 2); }" == some []
#guard (idsAt? false "typedef int (*F)(double); int h(F f, int x) { return f == 0 ? x : 0; }") == some []
#guard (idsAt? false "typedef int (*F)(double); int h(F f) { return f(0); }").map (·.contains "slice.type") == some true
-- Without the flag a floating type deeper than the immediate pointee is
-- admitted where no call passes it: a pointer to a function taking such
-- a pointer, called with one.
#guard idsAt? false "typedef float (*F)(float); int run(int (*g)(F), F f) { return g(f); }" == some []
#guard ids? "typedef double (*F8)(double, double, double, double, double, double, double, double); double h(F8 f) { return f(1, 2, 3, 4, 5, 6, 7, 8); }" == some []
#guard anyMsg? "typedef double (*F9)(double, double, double, double, double, double, double, double, double); double h(F9 f) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9); }"
  "with 9 parameters of class SSE; the slice passes at most 8" == some true

/-! ### Enumerated objects (docs/design/ENUMS.md E3-i): the intake's sites

Named tests for the `ei-*` mutants (scripts/mutation_check.py): each
pins one site of the enumerated types' admission (E3-i, and E3-ii for
signatures) or of a refusal that stays until E3b, E5 or a later item. -/

open Lean Elab Tactic in
/-- Fail the tactic unless `a == b`. -/
private def expectEqI {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- Entry 0 a complete `enum E { A }` compatible with `kind`. -/
private def esK (kind : IntKind) : Array EnumInfo :=
  #[{ tag := some "E", compatible := kind, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }]
private def eQ : QualType := .mk (.enum 0) {} none

/-- Enumerated scalars, arrays and their loads and stores are in the
slice (`CType.slice?`'s enumerated arm). -/
theorem ei_enum_object_admitted : True := by
  run_tac expectEqI (ids? "enum e { A, B }; enum e g = B; int f(void) { enum e a[2] = { A, B }; g = a[1]; return g; }") (some [])
  trivial

/-- An enumerated object beside a volatile access is in the slice. -/
theorem ei_enum_beside_volatile_admitted : True := by
  run_tac expectEqI (ids? "enum e { A }; volatile int v; int f(void) { enum e x = A; v = 1; return x; }") (some [])
  trivial

/-- A one-byte (`packed`) enumerated object is in since E5a, compatible
with `unsigned char` or (with a negative constant) `signed char`: objects,
members, arrays, pointers, parameters and results. -/
theorem e5a_onebyte_admitted : True := by
  run_tac expectEqI (ids? "enum __attribute__((packed)) P { A }; enum P g; int f(void) { return 0; }") (some [])
  run_tac expectEqI (ids? ("enum __attribute__((packed)) P { A, B = 200 }; enum __attribute__((packed)) Q { QM = -1, QB = 100 }; " ++
    "struct s { char c; enum P p; enum Q q[2]; } g = { 1, B, { QM, QB } }; " ++
    "static enum Q id(enum Q a) { return a; } int f(enum P *x) { enum Q v = id(g.q[0]); v++; return *x + v + g.p; }")) (some [])
  trivial

/-- A one-byte enumerated access counts as a byte access for
`slice.union-unseq` (`Expr.reprAccess`), as a character one does: its
chunk is one byte, and `Touch.Same` asks the size, not the type. A wider
enumerated access does not. -/
theorem e5a_onebyte_repr_unseq : True := by
  run_tac expectEqI (ids? "enum __attribute__((packed)) P { A }; union u { unsigned i; enum P c; }; void f(union u *g, enum P *q) { g->i = (*q = A); }") (some ["slice.union-unseq"])
  run_tac expectEqI (ids? "enum __attribute__((packed)) P { A }; union u { unsigned i; enum P c; }; void f(union u *g, enum P *q) { g->i = (*q += 1); }") (some ["slice.union-unseq"])
  run_tac expectEqI (ids? "enum __attribute__((packed)) P { A }; union u { unsigned i; enum P c; }; void f(union u *g, enum P *q) { g->i = ++*q; }") (some ["slice.union-unseq"])
  run_tac expectEqI (ids? "enum __attribute__((packed)) P { A }; union u { unsigned i; enum P c; }; int f(union u *g, enum P *q) { return ((g->i = 2) != 0) + *q; }") (some ["slice.union-unseq"])
  run_tac expectEqI (ids? "union u { unsigned i; unsigned char c; }; void f(union u *g, unsigned char *q) { g->i = (*q = 1); }") (some ["slice.union-unseq"])
  run_tac expectEqI (ids? "enum E { A }; union u { unsigned i; enum E c; }; void f(union u *g, enum E *q) { g->i = (*q = A); }") (some [])
  trivial

/-- C23 `enum B : bool`, a one-byte enumerated type with `_Bool`'s
representation, stays out (`enumSliceKind?`). -/
theorem e5a_boolenum_refused : True := by
  run_tac expectEqI ((ids23? "enum B : bool { F, T }; enum B g; int f(void) { return 0; }").map (·.contains "slice.type")) (some true)
  trivial

/-- A GNU enumeration with a constant outside `int` (its constants of
the enumerated type, no fixed underlying type) is in the slice since
docs/design/ENUMS.md E3b, with GCC 14's types: objects, members, arrays,
parameters, results, calls and its constants as values, those that fit
`int` (`N`) too. -/
theorem e3b_gnuwide_admitted : True := by
  run_tac expectEqI (ids? "enum w { N = 1, WIDE = 4294967296UL }; enum w g; int f(void) { return 0; }") (some [])
  run_tac expectEqI (ids? ("enum w { N = 1, WIDE = 4294967296UL }; struct s { int x; enum w k[2]; }; struct s g = { 1, { N, WIDE } }; " ++
    "static enum w id(enum w a) { return a; } unsigned long f(void) { enum w v = id(g.k[1]); v++; return v + N - WIDE; }")) (some [])
  run_tac expectEqI (ids? "enum m { MA = -1, MB = 0x80000000u }; long f(enum m *p) { switch (*p) { case MA: return 1; case MB: return 2; default: return 0; } }") (some [])
  -- `Typed` takes the constants as values of the enumerated type, in its
  -- compatible type's range (`constOk`): `WIDE` is not in `int`'s.
  run_tac expectEqI ((elab? "enum w { N = 1, WIDE = 4294967296UL }; unsigned long f(void) { enum w v = WIDE; return v - N; }").map
    VerifiedCC.Frontend.Typed.check) (some true)
  trivial

/-- The slice kind of a GNU enumeration with a constant outside `int` is
its compatible type (`enumSliceKind?`, since E3b): `unsigned long` for
`enum w`, `long` for `enum m`, `unsigned int` for `enum q`, the
frontend's types (`SemTestsEnumAbiFrontend.frontend_enum_wide`). -/
theorem e3b_gnuwide_kind : True := by
  run_tac do
    let some p := elab? "enum w { N = 1, WIDE = 4294967296UL }; enum m { MA = -1, MB = 0x80000000u }; enum q { QA = 0xFFFFFFFFu };"
      | throwError "elaboration failed"
    expectEqI ((List.range 3).map (enumSliceKind? p.enums ·)) [some IntKind.ulong, some IntKind.long, some IntKind.uint]
  trivial

/-- Parameters of a type holding an enumerated type, through a pointer
or a pointer to an array, are in the slice since E3-ii. -/
theorem ei_enum_ptr_param_admitted : True := by
  run_tac expectEqI (ids? "enum e { A }; int f(enum e *p) { return 0; }") (some [])
  run_tac expectEqI (ids? "enum e { A }; int f(enum e (*p)[2]) { return 0; }") (some [])
  trivial

/-- An enumerated parameter and result are in the slice since E3-ii, at
the function type and at the parameter object; a named enumerated
parameter of a variadic definition since E5, as a named `unsigned` one
(`C.vaTy` places it as its compatible integer type). -/
theorem ei_enum_param_admitted : True := by
  run_tac expectEqI (ids? "enum e { A }; enum e f(enum e x) { return x; }") (some [])
  trivial
theorem ei_enum_va_named_admitted : True := by
  run_tac expectEqI (ids? "enum e { A }; int f(enum e x, ...) { return 0; }") (some [])
  run_tac expectEqI (ids? "enum s { SA = -1 }; int f(int n, enum s x, ...) { return 0; }") (some [])
  run_tac expectEqI (ids? "int f(unsigned x, ...) { return 0; }") (some [])
  trivial

/-- A pointer to a function taking an enumerated parameter has a slice
type since E3-ii (`sigPart?`), but since E3-ii round 3 a site of that
type is refused (`checkEnumFnSites`): the global and its use. -/
theorem ei_fnptr_enum_site_refused : True := by
  run_tac expectEqI (ids? "enum e { A }; int (*fp)(enum e); int f(void) { return fp != 0; }") (some ["slice.type", "slice.type"])
  trivial

/-- The default argument promotion of an enumerated argument, to a
variadic function or one called without a prototype, is in since E5
(`checkConv`: a conversion between integer types). -/
theorem ei_enum_vararg_admitted : True := by
  run_tac expectEqI (ids? "enum e { A, B }; int g(int n, ...); int f(void) { enum e x = B; return g(1, x); }") (some [])
  run_tac expectEqI (ids? "enum e { A, B }; int g(); int f(void) { enum e x = B; return g(x); } int g(x) unsigned x; { return (int)x; }") (some [])
  run_tac expectEqI (ids? "enum w { W = 0x100000000 }; int g(int n, ...); int f(void) { enum w x = W; return g(1, x); }") (some [])
  trivial

/-- `va_arg` of an enumerated type of the slice whose compatible type
the default argument promotions leave unchanged is in since E5
(`Slice.vaArgTyMsgIn?`), read at that type (`C.vaTy`): `unsigned int`,
`int`, and `unsigned long` for a GNU-wide one. -/
theorem ei_enum_va_arg_admitted : True := by
  run_tac expectEqI (ids? "enum e { A }; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); enum e x = __builtin_va_arg(ap, enum e); __builtin_va_end(ap); return (int)x; }") (some [])
  run_tac expectEqI (ids? "enum s { SA = -1 }; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); enum s x = __builtin_va_arg(ap, enum s); __builtin_va_end(ap); return (int)x; }") (some [])
  run_tac expectEqI (ids? "enum w { WA = 0x100000000 }; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); enum w x = __builtin_va_arg(ap, enum w); __builtin_va_end(ap); return (int)x; }") (some [])
  trivial

/-- `va_arg` of an enumerated type whose compatible type the default
argument promotions change (a GCC `packed` one compatible with
`unsigned short`, whose argument arrives as `int`, C17 6.5.2.2p7) stays
out (`Slice.vaArgTyMsgIn?`: `vaArgEnumPromotedMsg`, `slice.expr`). -/
theorem ei_enum_va_arg_promoted_refused : True := by
  run_tac expectEqI (anyMsg? "enum __attribute__((packed)) P { PA = 300 }; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); enum P x = __builtin_va_arg(ap, enum P); __builtin_va_end(ap); return (int)x; }"
    "a va_arg of an enumerated type whose compatible type is _Bool, a character type or short is outside the slice") (some true)
  run_tac expectEqI ((ids? "enum __attribute__((packed)) P { PA = 300 }; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); enum P x = __builtin_va_arg(ap, enum P); __builtin_va_end(ap); return (int)x; }").map (·.contains "slice.expr")) (some true)
  trivial

/-- An enumerated member outside the slice (C23's `enum B : bool`) is
refused (`memberEnumOk`); one of the slice is in, a one-byte (`packed`)
one too since E5a. -/
theorem ei_member_boolenum_refused : True := by
  run_tac expectEqI ((ids23? "enum B : bool { A }; struct s { enum B k; int x; }; struct s g; int f(void) { return g.x; }").map (·.contains "slice.type")) (some true)
  run_tac expectEqI (ids? "enum __attribute__((packed)) P { A }; struct s { enum P k; int x; }; struct s g; int f(void) { g.k = A; return g.k + g.x; }") (some [])
  run_tac expectEqI (ids? "enum e { A }; struct s { enum e k; int x; }; struct s g; int f(void) { g.k = A; return g.k; }") (some [])
  trivial

/-- A static structure holding an enumerated array initialised from a
wide string is refused (`checkGlobalEnumStr`; c17-139). -/
theorem ei_static_enum_wstr_refused : True := by
  run_tac expectEqI (ids? "enum E { A = 0 }; struct S { enum E m[3]; int x; }; struct S s = { U\"ab\", 1 };") (some ["slice.init"])
  run_tac expectEqI (ids? "enum E { A = 0 }; enum E a[] = U\"ab\";") (some ["slice.init"])
  trivial

/-- `Typed` takes an enumerated parameter type since E3-ii (`sigTyOk`),
and a named enumerated parameter of a variadic definition since E5
(`Typed.func`). -/
theorem ei_typed_enum_param_admitted : True := by
  run_tac expectEqI ((elab? "enum e { A }; int f(enum e x) { return 0; }").map (VerifiedCC.Frontend.Typed.checkAt false)) (some true)
  trivial
theorem ei_typed_enum_va_named_admitted : True := by
  run_tac expectEqI ((elab? "enum e { A }; int f(enum e x, ...) { return 0; }").map fun p =>
    (VerifiedCC.Frontend.Typed.checkAt false p, VerifiedCC.Frontend.Typed.checkAt true p,
      VerifiedCC.Frontend.Typed.checkAt true p true false)) (some (true, true, true))
  run_tac expectEqI ((elab? "int f(unsigned x, ...) { return 0; }").map fun p =>
    (VerifiedCC.Frontend.Typed.checkAt false p, VerifiedCC.Frontend.Typed.checkAt true p,
      VerifiedCC.Frontend.Typed.checkAt true p true false)) (some (true, true, true))
  trivial

/-- `Typed` takes an argument of enumerated type passed to an `int`
parameter of its compatible type without a conversion since E3-ii
(`argList`, at their one slice type), and one of type `int`, without
the floats slice (`argList`'s first arm). -/
private def callArg (aq : QualType) : Program :=
  { unit #[{ fnSym "g" with type := .mk intQ [intQ] false true, body := none, definition := .none },
      mkFn "f" "t.c" .external [] #[] (.block #[] #[.ret (some (.mk (.call (.mk (.conv .functionDecay
        (.mk (.var (.global "g")) intQ .lvalue (at_ "t.c")) false false []) intQ .rvalue (at_ "t.c"))
        #[ex (.intConst 0) aq] (.mk intQ [intQ] false true) false) intQ .rvalue (at_ "t.c")))])] with
    enums := esK .int }
theorem ei_typed_enum_arg_admitted :
    (VerifiedCC.Frontend.Typed.checkAt false (callArg eQ), VerifiedCC.Frontend.Typed.checkAt false (callArg intQ)) =
      (true, true) := by
  decide +kernel

/-- A trailing argument of a variadic call, and an argument of a call
without a prototype, of enumerated type (built here without the default
argument promotion the frontend gives every such argument) stay out:
refused by the intake (`checkVaArgs`, `checkUnprotoArgs`:
`enumVaReject`, `slice.type`) and, for the variadic call, by `Typed`
(`callArity`), as such a value has no variadic class; an `int` argument
is in. -/
private def callWith (gty : FunType) (args : Array Expr) : Program :=
  { unit #[{ fnSym "g" with name := "g", type := gty, body := none, definition := .none },
      mkFn "f" "t.c" .external [] #[] (.block #[] #[.ret (some (.mk (.call (.mk (.conv .functionDecay
        (.mk (.var (.global "g")) intQ .lvalue (at_ "t.c")) false false []) intQ .rvalue (at_ "t.c"))
        args gty false) intQ .rvalue (at_ "t.c")))])] with
    enums := esK .uint }
private def vaTyI : FunType := .mk intQ [intQ] true true
private def upTyI : FunType := .mk intQ [] false false
private def msgIn (p : Program) (pat : String) : Bool :=
  (check p).toList.any fun r => (r.message.splitOn pat).length > 1
theorem ei_enum_va_trailing_refused : True := by
  run_tac expectEqI (idsOf (check (callWith vaTyI #[ex (.intConst 0) intQ, ex (.intConst 0) eQ])),
    idsOf (check (callWith vaTyI #[ex (.intConst 0) intQ, ex (.intConst 0) intQ]))) (["slice.type"], [])
  run_tac expectEqI (msgIn (callWith vaTyI #[ex (.intConst 0) intQ, ex (.intConst 0) eQ])
    "a variadic argument of 'g' has type 'enum E', outside the slice: a trailing argument of a variadic call or an argument of a call without a prototype is passed after the default argument promotions") true
  -- An atomic one too (`CType.enumVal`'s atomic arm).
  run_tac expectEqI (msgIn (callWith vaTyI #[ex (.intConst 0) intQ, ex (.intConst 0) (.mk (.atomic (.enum 0) 4 4) {} none)])
    "and an enumerated type has no variadic class") true
  trivial
theorem ei_typed_enum_va_trailing_refused : True := by
  run_tac expectEqI (VerifiedCC.Frontend.Typed.checkAt false (callWith vaTyI #[ex (.intConst 0) intQ, ex (.intConst 0) eQ]),
    VerifiedCC.Frontend.Typed.checkAt false (callWith vaTyI #[ex (.intConst 0) intQ, ex (.intConst 0) intQ])) (false, true)
  trivial
theorem ei_enum_unproto_arg_refused : True := by
  run_tac expectEqI (msgIn (callWith upTyI #[ex (.intConst 0) eQ])
    "an argument of 'g', called without a prototype, has type 'enum E', outside the slice: a trailing argument of a variadic call",
    msgIn (callWith upTyI #[ex (.intConst 0) intQ]) "and an enumerated type has no variadic class") (true, false)
  trivial

/-- `Typed` compares a call's type with the callee's within the unit
(`calleeCompat`, `C.funCompatIn` with `C.EnumCmp.within`) since E3-ii: a
block-scope `int g(unsigned)` calls a definition `int g(enum E x)`, `E`
compatible with `unsigned int` (C17 6.7.2.2p4). The file-scope `g` is
hidden by an object there, so the block-scope declaration forms no
composite type with it (6.2.7p4) and the call is through `int (unsigned)`,
not the definition's type. -/
theorem ei_typed_callee_enum_compat_admitted : True := by
  run_tac expectEqI ((elab? "enum E { A }; int g(enum E x) { return x; } int f(void) { int g = 0; { int g(unsigned); return g(1); } }").map
    fun p => ((check p).toList.map (·.id), VerifiedCC.Frontend.Typed.check p)) (some ([], true))
  trivial

/-- `Typed.check` (at the volatile views, `sliceV?`) takes enumerated
objects. -/
theorem ei_typed_enum_object_admitted : True := by
  run_tac expectEqI ((elab? "enum e { A, B }; enum e g = B; int f(void) { enum e a[2] = { A, B }; g = a[1]; return g; }").map
    VerifiedCC.Frontend.Typed.check) (some true)
  trivial

/-- `Typed` refuses a compound assignment and an increment computed in
an enumerated type (`node'`; the frontend computes in a promoted type,
C17 6.3.1.8), and takes them computed in `int`. -/
private def withPE (ss : Array Stmt) : Program := { withP ss with enums := esK .int }
theorem ei_typed_enum_compute_refused :
    (VerifiedCC.Frontend.Typed.check (withPE #[.expr (ex (.compoundAssign .add (.signed 32) derefP i0 eQ .usualArith .assign false) intQ)]),
      VerifiedCC.Frontend.Typed.check (withPE #[.expr (ex (.compoundAssign .add (.signed 32) derefP i0 intQ .usualArith .assign false) intQ)]),
      VerifiedCC.Frontend.Typed.check (withPE #[.expr (ex (.incDec false true derefP (.signed 32) eQ false) intQ)]),
      VerifiedCC.Frontend.Typed.check (withPE #[.expr (ex (.incDec false true derefP (.signed 32) intQ false) intQ)])) =
      (false, true, false, true) := by
  decide +kernel

/-- A pointer subtraction of an enumerated type (compatible with `long`)
is refused by the intake and by `Typed` (`Red.ptrDiff` needs `.int k`). -/
private def withPL (ss : Array Stmt) : Program := { withP ss with enums := esK .long }
theorem ei_ptr_diff_enum_refused :
    (idsOf (check (withPL #[.expr (ex (.ptrDiff pV pV 4) eQ)])),
      VerifiedCC.Frontend.Typed.check (withPL #[.expr (ex (.ptrDiff pV pV 4) eQ)])) = (["slice.type"], false) := by
  decide +kernel

/-- A call without a prototype through a pointer to a function passes
pointers only (`unprotoPtrArg`), since E3-ii a pointer to an enumerated
type too, as a pointer to `int`; since E3-ii round 3 the function type
the call is checked at, from its arguments' types, names `enum e` and
is refused (`checkEnumFnSites`, `callTwin?`). -/
theorem ei_unproto_enum_ptr_arg_refused : True := by
  run_tac expectEqI (ids? "enum e { A }; int f(int (*g)()) { enum e x = A; return g(&x); }") (some ["slice.type"])
  run_tac expectEqI (ids? "int f(int (*g)()) { int x = 0; return g(&x); }") (some [])
  trivial

/-- An enumerated member two bytes wide (a packed enumeration with an
enumerator of 256: GCC gives it two bytes, compatible with `unsigned
short`) is in the slice (`enumSliceKind?`'s size test), beside the
one-byte control of `ei_member_onebyte_refused`. -/
theorem ei_member_twobyte_admitted : True := by
  run_tac expectEqI (ids? "enum __attribute__((packed)) P { A, B = 256 }; struct s { enum P k; int x; }; struct s g; int f(void) { g.k = B; return g.k; }") (some [])
  trivial

/-- `memcpyLen?`'s direct arm: a constant of an enumerated type compatible
with `unsigned long` is a `__builtin_memcpy` size from 0 to 4096, and
4097 is not (`memcpySize?`); one compatible with `unsigned int` is not
`size_t`. The source fixtures above reach the converted arm only. -/
theorem ei_memcpy_enum_len_direct :
    (VerifiedCC.Frontend.Slice.memcpyLen? (esK .ulong) (ex (.intConst 0) eQ),
      VerifiedCC.Frontend.Slice.memcpyLen? (esK .ulong) (ex (.intConst 4096) eQ),
      VerifiedCC.Frontend.Slice.memcpyLen? (esK .ulong) (ex (.intConst 4097) eQ),
      VerifiedCC.Frontend.Slice.memcpyLen? (esK .uint) (ex (.intConst 16) eQ)) =
      (some 0, some 4096, none, none) := by
  decide +kernel

/-! Implicit conversions between pointers to types compatible only
through an enumerated type (Codex round 1 on E3-i, P1): `enum E` is
compatible with `unsigned int` (C17 6.7.2.2p4), so C17 converts no value
between `enum E *` and `unsigned int *` at a comparison, a conditional's
arms, an assignment, an initialisation, an argument or a return; the
semantics takes the frontend's implicit `pointerToPointer` as a
conversion between different pointer types, whose alignment premises
make it undefined for a misaligned pointer (here `(enum E *)1UL`, never
dereferenced). The slice refuses each, also since E3-ii
(`Slice.enumPtrCompat`, `slice.conv`); with a cast (`cst`, C17
6.3.2.3p7) each is in, and so are `enum E *` to and from `void *` and to
`const enum E *`. -/

private def epc (body : String) : String :=
  "enum E { A }; enum E *gp; int g(unsigned int *q) { return q != 0; } " ++ body

theorem ei_enum_ptr_compat_refused : True := by
  -- A comparison.
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == q; }")) (some ["slice.conv"])
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == (enum E *)q; }")) (some [])
  -- Either arm of a conditional.
  run_tac expectEqI (ids? (epc "int f(int k) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return (k ? p : q) != 0; }")) (some ["slice.conv"])
  run_tac expectEqI (ids? (epc "int f(int k) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return (k ? q : p) != 0; }")) (some ["slice.conv"])
  run_tac expectEqI (ids? (epc "int f(int k) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return (k ? (unsigned int *)p : q) != 0; }")) (some [])
  -- An assignment.
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q; q = p; return q != 0; }")) (some ["slice.conv"])
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q; q = (unsigned int *)p; return q != 0; }")) (some [])
  -- An automatic initialisation.
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = p; return q != 0; }")) (some ["slice.conv"])
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)p; return q != 0; }")) (some [])
  -- An argument.
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; return g(p); }")) (some ["slice.conv"])
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; return g((unsigned int *)p); }")) (some [])
  -- A returned value.
  run_tac expectEqI (ids? (epc "unsigned int *h(void) { return gp; }")) (some ["slice.conv"])
  run_tac expectEqI (ids? (epc "unsigned int *h(void) { return (unsigned int *)gp; }")) (some [])
  -- The message names both pointer types.
  run_tac expectEqI (anyMsg? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = p; return q != 0; }")
    "an implicit conversion from 'pointer to enum E' to 'pointer to unsigned int', pointers to compatible types that differ through an enumerated type") (some true)
  trivial

theorem ei_enum_ptr_compat_admitted : True := by
  run_tac expectEqI (ids? (epc "int f(void) { enum E *p = (enum E *)1UL; void *v = p; enum E *r = v; const enum E *c = p; return r == c; }")) (some [])
  trivial

/-- `Typed` refuses the same implicit conversion, in both of its
`pointerToPointer` arms (a cast, or not `Slice.enumPtrCompat`): the
ordinary one (`Typed.check`, and without the floats or volatile views)
and the variably modified one (`vla := true`); with a cast, it types it. -/
private def typedAt? (floats vla vol : Bool) (src : String) : Option Bool :=
  (elab? src).map fun p => VerifiedCC.Frontend.Typed.checkAt floats p vla vol
theorem ei_typed_enum_ptr_compat_refused : True := by
  run_tac expectEqI ((elab? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == q; }")).map
    VerifiedCC.Frontend.Typed.check) (some false)
  run_tac expectEqI ((elab? (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == (enum E *)q; }")).map
    VerifiedCC.Frontend.Typed.check) (some true)
  run_tac expectEqI (typedAt? false false false (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == q; }"),
    typedAt? false false false (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == (enum E *)q; }")) (some false, some true)
  run_tac expectEqI (typedAt? true true true (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == q; }"),
    typedAt? true true true (epc "int f(void) { enum E *p = (enum E *)1UL; unsigned int *q = (unsigned int *)1UL; return p == (enum E *)q; }")) (some false, some true)
  trivial

/-- `Typed`'s variably modified path (`vla := true`, dormant in the
shipped intake) takes what the ordinary one does since E3-ii: a
signature holding an enumerated type, of a definition (its parameter
objects and `funTypeOkV`), of its result, and of a call (`funTypeOkV` of
the call's type), as the `int` controls. -/
theorem ei_typed_vla_enum_admitted : True := by
  run_tac expectEqI (typedAt? true true true "enum E { A }; int f(enum E *p) { return 0; }", typedAt? true true true "int f(int *p) { return 0; }") (some true, some true)
  run_tac expectEqI (typedAt? true true true "enum E { A }; enum E *f(void) { return 0; }", typedAt? true true true "int *f(void) { return 0; }") (some true, some true)
  run_tac expectEqI (typedAt? true true true "enum E { A }; enum E *g(void); int f(void) { return g() != 0; }",
    typedAt? true true true "int *g(void); int f(void) { return g() != 0; }") (some true, some true)
  run_tac expectEqI (typedAt? true true true "enum E { A }; int g(enum E *p); int f(void) { return g(0); }",
    typedAt? true true true "int g(int *p); int f(void) { return g(0); }") (some true, some true)
  trivial

/-- The variably modified path needs the integer types themselves, not
an enumerated one compatible with them, for a hidden bound or stride
(`qIsSizeT`: here a `vmPtrAdd`'s stride of an enumerated type compatible
with `unsigned long`) and for a `vmPtrDiff`'s result (one compatible
with `long`). `C.Red.vlaBoundL` matches a hidden bound object's raw type
and `C.Red.vmPtrDiff` its result's; a stride or canonical size of raw
`size_t` is a typing invariant. The integer controls are typed. -/
private def withPK (k : IntKind) (ss : Array Stmt) : Program := { withP ss with enums := esK k }
theorem ei_typed_vla_raw_int :
    (VerifiedCC.Frontend.Typed.checkAt true (withPK .ulong #[.expr (ex (.vmPtrAdd pV i0 (ex (.intConst 4) ulQ) false) ipQ)]) true true,
      VerifiedCC.Frontend.Typed.checkAt true (withPK .ulong #[.expr (ex (.vmPtrAdd pV i0 (ex (.intConst 4) eQ) false) ipQ)]) true true,
      VerifiedCC.Frontend.Typed.checkAt true (withPK .long #[.expr (ex (.vmPtrDiff pV pV (ex (.intConst 4) ulQ)) (.mk (.int .long) {} none))]) true true,
      VerifiedCC.Frontend.Typed.checkAt true (withPK .long #[.expr (ex (.vmPtrDiff pV pV (ex (.intConst 4) ulQ)) eQ)]) true true) =
      (true, false, true, false) := by
  decide +kernel

/-- A static structure's member array of an enumerated type initialised
from a wide string is refused with a message naming the array type it
holds (`enumArrIn?`), so the tracker credits it to enums-abi as it does
the standalone array's. -/
theorem ei_static_enum_wstr_member_message : True := by
  run_tac expectEqI (anyMsg? "enum E { A = 0 }; struct S { enum E m[3]; int x; }; struct S s = { U\"ab\", 1 };"
    "which holds an array of an enumerated type ('array of enum E')") (some true)
  run_tac expectEqI (anyMsg? "enum E { A = 0 }; enum E a[] = U\"ab\";" "of type 'array of enum E', which holds an array of an enumerated type") (some true)
  trivial

/-! ### Results returned in memory (Quake Q5 PR 4)

`Slice.retMemDefOk` admits a definition whose structure result is
returned in memory (`C.retInMem`: the slice's structures of over 16
bytes) when the result is a structure the slice assigns (`copyOk`), its
type has a prototype (possibly from a compatible earlier declaration,
C17 6.2.7) and no ellipsis; `checkStmt` admits its `return x;` of a
non-volatile local (`retMemOperand`), only in such a definition
(`memRes`). A call in the units of a function with such a result is
refused at the call's structure value (`checkExpr`), and a declaration
of one without a body where the unit uses it (`checkFunType`), until PR
C2. docs/C-SEMANTICS.md, `c17-1526-1`; docs/COMPLETENESS.md, *Refused:
results returned in memory*. -/

/-- The struct of three `long`s, 24 bytes. -/
private def s24 : String := "struct S { long a, b, c; }; "

open Lean Elab Tactic in
/-- A check of a named test (the mutation tests name declarations). -/
private def chk (what : String) (ok : Bool) : TacticM Unit :=
  unless ok do throwError "failed: {what}"

/-- Whether `check` refuses the result of the function `fn` at its
declaration (`checkFunType`'s `slice.type`, at `fn`'s location), whatever
else it refuses: a refusal of the return operand or of a local does not
count. -/
private def resultRefused? (src : String) (fn : String := "f") : Option Bool :=
  (elab? src).map fun p =>
    let loc := (p.functions.toList.find? (·.name == fn)).map (·.loc)
    (check p).toList.any fun r =>
      r.id == "slice.type" && r.message.startsWith s!"the result of '{fn}'" && r.loc == loc

/-- Whether `check` gives a refusal `id` whose message starts with `pre`. -/
private def refusedWith? (src id pre : String) : Option Bool :=
  (elab? src).map fun p => (check p).toList.any fun r => r.id == id && r.message.startsWith pre

-- Admitted: the definition and its `return x;`, also through `_Generic`;
-- a `const` written on the result (the frontend records the unqualified
-- type, C17 6.7.6.3p5); the trace_t shape with `unsigned` flags.
theorem retmem_admission : True := by
  run_tac chk "a 24-byte result admitted" ((ids? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }") == some []))
  -- An enumerated member of a kind of the slice: a member since
  -- docs/design/ENUMS.md E3-i, copied since E4 (`copyTyOk`), so
  -- `retMemDefOk` admits the result.
  run_tac chk "an enumerated member: admitted (Enums E4)" ((ids? "typedef enum { qfalse, qtrue } qboolean; struct S { qboolean b; long a, c; }; struct S f(long x) { }" ==
    some []))
  run_tac chk "a volatile member: the result refused (copyOk)" ((ids? "struct S { volatile long a; long b, c; }; struct S f(long x) { }" == some ["slice.type"]))
  run_tac chk "no local: admitted" ((ids? (s24 ++ "struct S f(long x) { }") == some []))
  trivial
#guard ids? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return _Generic(x, long: s); }") == some []
#guard ids? (s24 ++ "const struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }") == some []
#guard ids? "typedef float vec3_t[3]; typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } mplane_t; typedef struct { unsigned allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; mplane_t plane; void *ent; } trace_t; trace_t g(int k) { trace_t t; t.allsolid = k; t.fraction = 1.0f; t.ent = 0; return t; }" == some []
-- Falling off the end (`C.Step.retOutMemMissing`) is admitted.
#guard ids? (s24 ++ "struct S f(long x) { if (x) { struct S s; s.a = x; s.b = x; s.c = x; return s; } }") == some []

/-- A definition written with `()` whose type has a prototype from a
compatible declaration (C17 6.2.7), before or after it: admitted, and
its type is the prototyped one of `f(void)`. -/
private def emptyBefore : String := s24 ++ "struct S f(void); struct S f() { struct S s; s.a = 1; s.b = 2; s.c = 3; return s; }"
private def emptyAfter : String := s24 ++ "struct S f() { struct S s; s.a = 1; s.b = 2; s.c = 3; return s; } struct S f(void);"
private def protoOf? (src : String) : Option (Bool × Nat) :=
  (elab? src).bind fun p => (p.functions.toList.find? (·.name == "f")).map fun f => (f.type.prototyped, f.type.params.length)
#guard [emptyBefore, emptyAfter].map ids? == [some [], some []]
#guard [emptyBefore, emptyAfter].map protoOf? == [some (true, 0), some (true, 0)]
#guard protoOf? (s24 ++ "struct S f(void) { struct S s; s.a = 1; s.b = 2; s.c = 3; return s; }") == some (true, 0)

/-- `f` of an elaborated program with the result's recorded qualifiers
`q`: the frontend strips ordinary top-level qualifiers, so only such a
program has them. -/
private def withRetQuals (p : Ast.Program) (q : Quals) : Ast.Program :=
  { p with functions := p.functions.map fun f =>
      if f.name == "f" then
        match f.type with
        | .mk (.mk t _ w) ps v pr => { f with type := .mk (.mk t q w) ps v pr }
      else f }

-- **The qualifier guard** (`f.type.ret.quals == {}`, #1396): an otherwise
-- admitted definition with a recorded `const` or `volatile` on its result
-- is refused at the result.
theorem retmem_quals : True := by
  run_tac chk "unqualified: admitted" (((elab? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }")).map fun p =>
    p.functions.toList.map (retMemDefOk p)) == some [true])
  run_tac chk "a recorded const: not admitted" (((elab? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }")).map fun p =>
    let p' := withRetQuals p { const := true }; p'.functions.toList.map (retMemDefOk p')) == some [false])
  run_tac chk "a recorded volatile: not admitted" (((elab? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }")).map fun p =>
    let p' := withRetQuals p { volatile := true }; p'.functions.toList.map (retMemDefOk p')) == some [false])
  run_tac chk "a recorded const: the result refused" (((elab? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }")).map fun p =>
    (check (withRetQuals p { const := true })).toList.any fun r => r.id == "slice.type" && r.message.startsWith "the result of 'f'") == some true)
  trivial

-- **The guard of `return x;`** (`memRes`): in a definition `retMemDefOk`
-- refuses (a 16-byte structure, returned in registers), the result is
-- refused and the ordinary value-expression checks (`checkExpr`) refuse
-- the return's lvalue conversion of the structure; with the guard dropped
-- the return would be admitted. The statement check itself admits the
-- return only with `memRes`. With `memRes`, a return inside a statement
-- expression stays refused (`seStmtsOk`).
theorem retmem_return_guard : True := by
  run_tac chk "a 16-byte result and its return refused" ((ids? "struct T { long a, b; }; struct T f(long x) { struct T s; s.a = x; s.b = x; return s; }" ==
    some ["slice.type", "slice.type", "slice.abi"]))
  run_tac chk "return x; admitted with memRes only" (((elab? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }")).map (fun p =>
    p.functions.toList.map fun f => match f.body with
      | some b => (idsOf (checkStmt p.enums f.loc b.body).rejections,
          idsOf (checkStmt p.enums f.loc b.body false true).rejections)
      | none => ([], [])) == some [(["slice.type"], [])]))
  run_tac chk "({ return s; }) refused in a memory-result definition" ((ids? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; ({ return s; }); }") ==
    some ["slice.stmt-expr"]))
  trivial

-- **Refused** (docs/COMPLETENESS.md, *Refused: results returned in
-- memory*), each asserted at the result's declaration (`resultRefused?`),
-- not by a refusal of the body:
-- a union result (`retInMem` is false; it is also outside the ABI domain);
#guard resultRefused? "union U { long a[3]; double d; }; union U f(long x) { union U u; u.a[0] = x; return u; }" == some true
-- (an enumerated member of a kind of the slice is admitted since Enums
-- E4: `copyTyOk`; see the admitted controls below);
-- a volatile member: C17 defines the return, `C.Red.loadAgg` has no rule;
#guard resultRefused? "struct S { volatile long a; long b, c; }; struct S f(long x) { struct S s; s.b = x; s.c = x; return s; }" == some true
-- a flexible array member, a complex member, a `long double` member;
#guard resultRefused? "struct S { long a, b, c; long d[]; }; struct S f(long x) { struct S s; s.a = x; return s; }" == some true
#guard resultRefused? "struct S { long a, b; _Complex double z; }; struct S f(long x) { struct S s; s.a = x; return s; }" == some true
#guard resultRefused? "struct S { long a, b; long double z; }; struct S f(long x) { struct S s; s.a = x; return s; }" == some true
-- a structure of more than `maxCopySize` bytes;
#guard resultRefused? "struct S { long a[513]; }; struct S f(long x) { struct S s; s.a[0] = x; return s; }" == some true
-- a K&R definition (no prototype) and a variadic one;
#guard resultRefused? (s24 ++ "struct S f(x) short x; { struct S s; s.a = x; s.b = x; s.c = x; return s; }") == some true
#guard resultRefused? (s24 ++ "struct S f(long x, ...) { struct S s; s.a = x; s.b = x; s.c = x; return s; }") == some true
-- the admitted controls: no result refusal, also with an enumerated
-- member (Enums E4) and Quake's `trace_t` with `qboolean` flags.
#guard resultRefused? "typedef enum { qfalse, qtrue } qboolean; struct S { qboolean b; long a, c; }; struct S f(long x) { struct S s; s.b = qtrue; s.a = x; s.c = x; return s; }" == some false
#guard ids? "typedef enum { qfalse, qtrue } qboolean; typedef float vec3_t[3]; typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } mplane_t; typedef struct { qboolean allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; mplane_t plane; void *ent; } trace_t; trace_t g(int k) { trace_t t; t.allsolid = qtrue; t.fraction = 1.0f; t.ent = 0; return t; }" == some []
#guard resultRefused? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }") == some false
-- a volatile parameter (`slice.volatile`, the parameter's own refusal);
#guard (ids? (s24 ++ "struct S f(volatile long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }")) == some ["slice.volatile"]
-- a return of another expression (#1359), refused at the operand: a
-- global, a volatile local, a call;
#guard ids? (s24 ++ "struct S g; struct S f(long x) { return g; }") == some ["slice.type"]
#guard refusedWith? (s24 ++ "struct S f(long x) { volatile struct S s; return s; }") "slice.type" "the lvalue conversion has type" == some true
#guard refusedWith? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; } struct S g(long x) { return f(x); }") "slice.type" "a call has type" == some true
-- a call in the units of a function with a structure result, direct or
-- through a pointer, at the call's structure value (`checkExpr`), and a
-- used declaration without a body at its result (an unused one passes).
#guard ids? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; } long use(long x) { f(x); return x; }") == some ["slice.type"]
#guard refusedWith? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; } long use(long x) { f(x); return x; }") "slice.type" "a call has type" == some true
#guard refusedWith? (s24 ++ "struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; } long use(long x) { return ((struct S (*)(long))f)(x).a; }") "slice.type" "a call has type" == some true
#guard resultRefused? (s24 ++ "struct S h(long x); void *p = (void *)h;") "h" == some true
#guard ids? (s24 ++ "struct S h(long x); long k(long x) { return x; }") == some []

/-- `Bounds` counts the result's address as an INTEGER parameter: 21
other INTEGER parameters are admitted, with up to 8 SSE ones; 22 INTEGER
(or 21 and 9 SSE) are refused (`bounds.params`). A scalar result with 22
INTEGER is admitted. The message names the address only when it counts. -/
private def params (n : Nat) (ty : String := "long") (pre : String := "a") : String :=
  ", ".intercalate ((List.range n).map fun i => s!"{ty} {pre}{i}")
private def boundsMsgs (p : Program) : List String := (VerifiedCC.Frontend.Bounds.check p).toList.map (·.message)
theorem retmem_bounds_hidden : True := by
  run_tac chk "21 INTEGER parameters and the address admitted" (((elab? (s24 ++ s!"struct S f({params 21}) \{ struct S s; s.a = a0; s.b = a0; s.c = a0; return s; }")).map boundsOf == some []))
  run_tac chk "22 INTEGER parameters and the address refused" (((elab? (s24 ++ s!"struct S f({params 22}) \{ struct S s; s.a = a0; s.b = a0; s.c = a0; return s; }")).map boundsOf == some ["bounds.params"]))
  run_tac chk "a scalar result with 22 INTEGER admitted" (((elab? s!"long f({params 22}) \{ return a0; }").map boundsOf == some []))
  run_tac chk "21 INTEGER and 8 SSE admitted" (((elab? (s24 ++ s!"struct S f({params 21}, {params 8 "double" "d"}) \{ struct S s; s.a = a0; s.b = a0; s.c = a0; return s; }")).map boundsOf == some []))
  run_tac chk "21 INTEGER and 9 SSE refused" (((elab? (s24 ++ s!"struct S f({params 21}, {params 9 "double" "d"}) \{ struct S s; s.a = a0; s.b = a0; s.c = a0; return s; }")).map boundsOf == some ["bounds.params"]))
  run_tac chk "the memory result's message" (((elab? (s24 ++ s!"struct S f({params 22}) \{ struct S s; s.a = a0; s.b = a0; s.c = a0; return s; }")).map boundsMsgs ==
    some ["the function 'f' has 23 parameters of class INTEGER (including the address of the memory result) and 0 of class SSE; the slice passes at most 22 (six in registers and the rest on the stack) and 8 (all in registers)"]))
  run_tac chk "the scalar message" (((elab? s!"long f({params 23}) \{ return a0; }").map boundsMsgs ==
    some ["the function 'f' has 23 parameters of class INTEGER and 0 of class SSE; the slice passes at most 22 (six in registers and the rest on the stack) and 8 (all in registers)"]))
  trivial

private def rdS : String := "struct S { unsigned char c; unsigned char a[4]; int n; }; struct S g; void *p = &g; int *q; struct S h; "

/-- **The `slice.pun` read lift: accesses read in place.**

A byte or aggregate access through a type-changing pointer conversion
written inline, outside `Slice.goodPun`, `Slice.wideChunk` and
`Slice.memberPun`, is admitted only when it is read in place
(`Slice.checkExpr`'s `rd`): the operand of an lvalue conversion, through
`.member` and through `*` of an array decay or of a decay plus an index.
It stays under `slice.pun-unseq` (docs/C-SEMANTICS.md, *Accesses read in
place*). The roots are pointer arithmetic, `(struct S *)((unsigned char
*)p + 1 - 1)`, which `Slice.memberPun` does not recognise. -/
theorem pun_read_in_place : True := by
  run_tac do
    let cases : List (String × Option (List String)) := [
      -- Reads in place: a member, an element of a member array (by `[]` and
      -- by `*` of the decay plus an index), a byte of a declared object, and
      -- a member of an aggregate designated through the conversion.
      ((rdS ++ "int f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->c; }"), some []),
      ((rdS ++ "int f(int i) { return ((struct S *)((unsigned char *)p + 1 - 1))->a[i]; }"), some []),
      ((rdS ++ "int f(int i) { return *(((struct S *)((unsigned char *)p + 1 - 1))->a + i); }"), some []),
      ((rdS ++ "int f(int i) { return ((unsigned char *)&g.n)[i]; }"), some []),
      ((rdS ++ "struct T { long a; long b; } t; int f(void) { return (*(struct S *)(&t.b + 1 - 1)).c; }"), some []),
      -- `*` of the bare decay, and a fresh read in place inside a call's
      -- argument.
      ((rdS ++ "int f(void) { return *((struct S *)((unsigned char *)p + 1 - 1))->a; }"), some []),
      ((rdS ++ "int sink(int); int f(void) { return sink(*((struct S *)((unsigned char *)p + 1 - 1))->a); }"), some []),
      -- Everything else stays refused: a store, a read-modify-write (compound
      -- assignment, increment), `&`, `&*`, an array decay used as a value (also
      -- plus an index), and an aggregate assignment's right operand.
      ((rdS ++ "void f(void) { ((struct S *)((unsigned char *)p + 1 - 1))->c = 1; }"), some ["slice.pun"]),
      ((rdS ++ "void f(void) { ((unsigned char *)&g.n)[0] = 1; }"), some ["slice.pun"]),
      ((rdS ++ "void f(void) { ((struct S *)((unsigned char *)p + 1 - 1))->c += 1; }"), some ["slice.pun"]),
      ((rdS ++ "void f(void) { ((struct S *)((unsigned char *)p + 1 - 1))->c++; }"), some ["slice.pun"]),
      ((rdS ++ "unsigned char *f(void) { return &((struct S *)((unsigned char *)p + 1 - 1))->c; }"), some ["slice.pun"]),
      ((rdS ++ "unsigned char *f(void) { return &*(unsigned char *)&g.n; }"), some ["slice.pun"]),
      ((rdS ++ "unsigned char *f(void) { return &*((struct S *)((unsigned char *)p + 1 - 1))->a; }"), some ["slice.pun", "slice.pun"]),
      ((rdS ++ "unsigned char *f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->a; }"), some ["slice.pun"]),
      ((rdS ++ "unsigned char *f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->a + 1; }"), some ["slice.pun"]),
      ((rdS ++ "struct T { long a; long b; } t; void f(void) { h = *(struct S *)(&t.b + 1 - 1); }"), some ["slice.pun"]),
      -- A converted aggregate destination; a decay passed as an argument,
      -- stored, and passed through a cast, a comma and a conditional.
      ((rdS ++ "struct T { long a; long b; } t; void f(void) { *(struct S *)(&t.b + 1 - 1) = h; }"), some ["slice.pun"]),
      ((rdS ++ "int sink(unsigned char *); int f(void) { return sink(((struct S *)((unsigned char *)p + 1 - 1))->a); }"), some ["slice.pun"]),
      ((rdS ++ "unsigned char *r; void f(void) { r = ((struct S *)((unsigned char *)p + 1 - 1))->a; }"), some ["slice.pun"]),
      ((rdS ++ "void *f(void) { return (void *)((struct S *)((unsigned char *)p + 1 - 1))->a; }"), some ["slice.pun"]),
      ((rdS ++ "unsigned char *f(void) { return (0, ((struct S *)((unsigned char *)p + 1 - 1))->a); }"), some ["slice.pun"]),
      ((rdS ++ "unsigned char *f(int k) { return k ? ((struct S *)((unsigned char *)p + 1 - 1))->a : g.a; }"), some ["slice.pun"]),
      -- The three programs design v1 was refuted by stay refused: a `memcpy`
      -- source operand (the address of a byte, c17-143), an escaping member
      -- address (#455), and a byte store into a function pointer object
      -- (c17-152).
      ("int f(void) { int a[65]; a[0] = 42; int *p = a, *q = a + 64; __builtin_memcpy(&p, &((unsigned char *)&q)[0], 1); return *p; }", some ["slice.pun"]),
      ("struct S { unsigned char c; }; static union U { unsigned i; struct S s; } g = { .i = 0 }; int f(void) { unsigned *q = (unsigned *)&g; unsigned char *p = &((struct S *)&g + 1 - 1)->c; return ((*q = 1u) != 0) + ((*p = 1) != 0); }", some ["slice.pun", "slice.pun"]),
      ("typedef int (*F)(int); static int f(int x) { return x + 1; } int g(void) { F p = f; ((unsigned char *)&p)[sizeof p - 1] = 0; return p(43); }", some ["slice.pun"]),
      -- The evidence shapes (membyte.c; quake common.c and sv_move.c; sqlite's
      -- `MemPage` read), refused by `slice.pun` before the lift.
      ("struct record { unsigned words[4]; unsigned tag; };
        unsigned byte_sum(const struct record *r) { unsigned s = 0; int i, k;
          for (i = 0; i < 4; i++) for (k = 0; k < 4; k++) s = s * 33u + ((const unsigned char *)&r->words[i])[k];
          return s; }", some []),
      ("typedef unsigned char byte; typedef struct { char name[56]; int filepos, filelen; } dpackfile_t;
        void CRC_ProcessByte(unsigned short *crc, byte data);
        void f(int n) { dpackfile_t info[64]; unsigned short crc = 0; int i;
          for (i = 0; i < n; i++) CRC_ProcessByte(&crc, ((byte *)info)[i]); }", some []),
      ("typedef unsigned char byte; typedef struct { float origin[3]; int enemy; } entvars_t;
        typedef struct edict_s { int free; entvars_t v; } edict_t;
        struct server { edict_t *edicts; } sv;
        float f(edict_t *ent) { return ent->v.origin[2] - ((edict_t *)((byte *)sv.edicts + ent->v.enemy))->v.origin[2]; }", some []),
      ("typedef struct MemPage { unsigned char isInit; int x; } MemPage;
        void *getExtra(void *p);
        int f(void *p) { return ((MemPage *)getExtra(p))->isInit != 0; }", some [])
    ]
    for (src, want) in cases do
      let got := ids? src
      unless got == want do throwError m!"{src}: got {repr got}, want {repr want}"
      -- The integer slice (`checkExpr`'s other arm) agrees on the programs
      -- without floating types.
      unless (src.splitOn "float").length > 1 do
        let got := idsAt? false src
        unless got == want do throwError m!"{src} (integer slice): got {repr got}, want {repr want}"
  trivial

-- A whole aggregate read by value through the conversion is outside the
-- slice anyway (`slice.type`, without `slice.pun`): an aggregate is only a
-- designator on the way to a scalar read in the read lift.
#guard (ids? (rdS ++ "int use(struct S); int f(void) { return use(*(struct S *)((unsigned char *)p + 1 - 1)); }")).map
    (fun l => (l.contains "slice.type", l.contains "slice.pun")) == some (true, false)
#guard (ids? (rdS ++ "int f(void) { struct S x = *(struct S *)((unsigned char *)p + 1 - 1); return x.c; }")).map
    (fun l => (l.contains "slice.type", l.contains "slice.pun")) == some (true, false)

/-- `pun_read_premise`'s definitional half: `Expr.mayOverlap` as the
argument reads it. -/
theorem pun_read_premise_def : @Expr.mayOverlap = fun cs e => Expr.unionPath cs e || Expr.derefBase e := rfl

/-- **`pun_read_premise`.** The read lift's soundness argument (docs/C-SEMANTICS.md, *Accesses read
in place*, **Premise**) relies on `Slice.Expr.mayOverlap` and
`Slice.FullFacts.riskyWrite` as they are: a nested write that is not
risky is to a declared object, or a member of one, with no union and no
dereference on the way. These cases pin both; a change that fails one
needs the argument re-checked. -/
theorem pun_read_premise : True := by
  run_tac do
    let cases : List (String × Option (List String)) := [
      -- Risky: a write through a dereference, a member reached through one,
      -- and a union member, beside a read in place.
      ((rdS ++ "int f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->c + (*q = 1); }"), some ["slice.pun-unseq"]),
      ((rdS ++ "struct S *r; int f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->c + (r->n = 1); }"), some ["slice.pun-unseq"]),
      ((rdS ++ "int a[2]; int f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->c + (a[1] = 1); }"), some ["slice.pun-unseq"]),
      ((rdS ++ "union V { int i; unsigned u; } v; int f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->c + (v.i = 1); }"), some ["slice.pun-unseq"]),
      -- Not risky: a declared scalar and a member of a declared structure (the
      -- root store of the full expression is sequenced, so not counted).
      ((rdS ++ "int x; int f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->c + (x = 1); }"), some []),
      ((rdS ++ "int f(void) { return ((struct S *)((unsigned char *)p + 1 - 1))->c + (g.n = 1); }"), some []),
      ((rdS ++ "int x; void f(void) { x = ((struct S *)((unsigned char *)p + 1 - 1))->c; }"), some []),
      -- The root exemption with a destination that would be risky when
      -- nested: a store and a compound assignment through `*q` at the
      -- root (also under a cast to `void`), and the same nested.
      ((rdS ++ "void f(void) { q = &g.n; *q = ((unsigned char *)&g.n)[0]; }"), some []),
      ((rdS ++ "void f(void) { (void)(*q = ((unsigned char *)&g.n)[0]); }"), some []),
      ((rdS ++ "void f(void) { *q += ((unsigned char *)&g.n)[0]; }"), some []),
      ((rdS ++ "void f(int k) { (void)(k ? (*q += ((unsigned char *)&g.n)[0]) : 0); }"), some ["slice.pun-unseq"]),
      ((rdS ++ "int x; void f(void) { x = (*q = ((unsigned char *)&g.n)[0]); }"), some ["slice.pun-unseq"]),
      -- A builtin's own write is a callee's (not in the footprint); a
      -- writer in its operands is nested.
      ((rdS ++ "int f(void) { return ((unsigned char *)&g.n)[0] + __builtin_add_overflow(2, 3, &g.n); }"), some []),
      ((rdS ++ "int y; int f(void) { return __builtin_add_overflow(((unsigned char *)&g.n)[0], *q = 1, &y); }"), some ["slice.pun-unseq"])
    ]
    for (src, want) in cases do
      let got := ids? src
      unless got == want do throwError m!"{src}: got {repr got}, want {repr want}"
  trivial

/-! Codex round 2 on E3-i, P3: the implicit pointer conversion at depth,
and enumerated types in function-pointer conversions and variadic
arguments. Each verdict is the intake's ids with `Typed.check`. -/

/-- The intake's ids and `Typed.check`'s verdict. -/
private def slTy? (src : String) : Option (List String × Bool) :=
  (elab? src).map fun p => ((check p).toList.map (·.id), VerifiedCC.Frontend.Typed.check p)

/-- `slTy?` with each refusal identifier once. -/
private def slTyD? (src : String) : Option (List String × Bool) :=
  (slTy? src).map fun (ids, t) => (ids.eraseDups, t)

/-- `Slice.enumPtrCompat` below the first pointer (P3.1): `enum E **`
against `unsigned **`, `enum E (*)[3]` against `unsigned (*)[3]`, and
`unsigned *` initialising a `const enum E *` are refused implicitly
(`slice.conv`) by the intake and by `Typed`; a cast of a pointer to an
aligned object is in. Under a dereference, `*(k ? p : q)` with `p` and
`q` pointing to the same aligned `enum E` object (the conditional read in
place, `checkExpr`'s `rd` path) is refused the same way, and with the arm
cast it is in. -/
theorem ei_enum_ptr_compat_deep : True := by
  run_tac expectEqI (slTy? "enum E { A }; int f(void) { enum E *x = 0; enum E **p = &x; unsigned *y = 0; unsigned **q = &y; return p == q; }") (some (["slice.conv"], false))
  run_tac expectEqI (slTy? "enum E { A }; int f(void) { enum E *x = 0; enum E **p = &x; unsigned *y = 0; unsigned **q = &y; return p == (enum E **)q; }") (some ([], true))
  run_tac expectEqI (slTy? "enum E { A }; int f(void) { enum E a[3]; enum E (*p)[3] = &a; unsigned b[3]; unsigned (*q)[3] = &b; return p == q; }") (some (["slice.conv"], false))
  run_tac expectEqI (slTy? "enum E { A }; int f(void) { enum E a[3]; enum E (*p)[3] = &a; unsigned b[3]; unsigned (*q)[3] = &b; return p == (enum E (*)[3])q; }") (some ([], true))
  run_tac expectEqI (slTy? "enum E { A }; int f(void) { unsigned u = 0; unsigned *q = &u; const enum E *c = q; return c != 0; }") (some (["slice.conv"], false))
  run_tac expectEqI (slTy? "enum E { A }; int f(void) { unsigned u = 0; unsigned *q = &u; const enum E *c = (const enum E *)q; return c != 0; }") (some ([], true))
  run_tac expectEqI (slTy? "enum E { A }; int f(int k) { enum E x = A; enum E *p = &x; unsigned *q = (unsigned *)&x; return *(k ? p : q); }") (some (["slice.conv"], false))
  run_tac expectEqI (slTy? "enum E { A }; int f(int k) { enum E x = A; enum E *p = &x; unsigned *q = (unsigned *)&x; return *(k ? (unsigned *)p : q); }") (some ([], true))
  trivial

/-- Function pointers (P3.2): a cast of a function taking an `enum E` to
`void (*)(unsigned)`, then a call through it; one returning `enum E` to
`unsigned (*)(void)`; and an enumerated signature inside an outer
function signature, on either side of the cast. In the slice since
E3-ii (`sigPart?`), refused since E3-ii round 3 (`checkEnumFnSites`,
`slice.type`: a foreign `packed` `enum E` may be compatible with both
sides), the `unsigned` controls staying in; `Typed` takes each. -/
theorem ei_fnptr_enum_conv_refused : True := by
  run_tac expectEqI (slTyD? "enum E { A }; void h(enum E e); int f(void) { void (*fp)(unsigned) = (void (*)(unsigned))h; fp(1); return 0; }") (some (["slice.type"], true))
  run_tac expectEqI (slTy? "void h(unsigned e); int f(void) { void (*fp)(unsigned) = h; fp(1); return 0; }") (some ([], true))
  run_tac expectEqI (slTyD? "enum E { A }; enum E h(void); int f(void) { unsigned (*fp)(void) = (unsigned (*)(void))h; return fp(); }") (some (["slice.type"], true))
  run_tac expectEqI (slTy? "unsigned h(void); int f(void) { unsigned (*fp)(void) = h; return fp(); }") (some ([], true))
  run_tac expectEqI (slTyD? "enum E { A }; void h(void (*cb)(enum E)); int f(void) { void (*fp)(void (*)(unsigned)) = (void (*)(void (*)(unsigned)))h; fp(0); return 0; }") (some (["slice.type"], true))
  run_tac expectEqI (slTy? "void h(void (*cb)(unsigned)); int f(void) { void (*fp)(void (*)(unsigned)) = h; fp(0); return 0; }") (some ([], true))
  run_tac expectEqI (slTyD? "enum E { A }; void h(void (*cb)(unsigned)); int f(void) { void (*fp)(void (*)(enum E)) = (void (*)(void (*)(enum E)))h; fp(0); return 0; }") (some (["slice.type"], true))
  trivial

/-- A variadic argument holding an enumerated type without a promotion
(P3.3): `&x` of an `enum E` object passed after `g`'s fixed parameter,
directly and through a pointer to `int (int, ...)`, is in the slice
since E3-ii, as `&x` of an `unsigned` is: a pointer is not promoted
(C17 6.5.2.2p7), and has the variadic class of a pointer (`C.vaClass`),
whatever it points to; a value of enumerated type has none, and is
passed at its promoted type (`checkVaArgs`, `enumVaReject`). -/
theorem ei_enum_vararg_ptr_admitted : True := by
  run_tac expectEqI (slTy? "enum E { A }; int g(int n, ...); int f(void) { enum E x = A; return g(1, &x); }") (some ([], true))
  run_tac expectEqI (slTy? "int g(int n, ...); int f(void) { unsigned x = 0; return g(1, &x); }") (some ([], true))
  run_tac expectEqI (slTy? "enum E { A }; int f(int (*gp)(int, ...)) { enum E x = A; return gp(1, &x); }") (some ([], true))
  run_tac expectEqI (slTy? "int f(int (*gp)(int, ...)) { unsigned x = 0; return gp(1, &x); }") (some ([], true))
  trivial

/-! Codex round 1 on E3-ii, P1. -/

/-- An implicit conversion between pointers to function pointers whose
signatures differ through an enumerated type (P1.1): `FE *` to `FU *`,
with `FE` `void (*)(enum E)` and `FU` `void (*)(unsigned)`, is refused
(`slice.conv`; `CType.enumHeld` looks into function types since E3-ii),
by the intake and by `Typed`, as is one through a pointer to an array of
them; with a cast, or between equal types, `Typed` takes it. Since round
3 every case is refused by the intake also as a site whose function type
names an enumerated type (`checkEnumFnSites`, `slice.type`). -/
theorem eii_enum_ptr_compat_fnptr : True := by
  run_tac expectEqI (slTyD? "enum E { A }; typedef void (*FE)(enum E); typedef void (*FU)(unsigned); int f(void) { FE *p = 0; FU *q = p; return q != 0; }") (some (["slice.conv", "slice.type"], false))
  run_tac expectEqI (slTyD? "enum E { A }; typedef void (*FE)(enum E); typedef void (*FU)(unsigned); int f(void) { FE *p = 0; FU *q = (FU *)p; return q != 0; }") (some (["slice.type"], true))
  run_tac expectEqI (slTyD? "enum E { A }; typedef void (*FE)(enum E); typedef void (*FU)(unsigned); int f(void) { FE a[2]; FE (*p)[2] = &a; FU (*q)[2] = p; return q != 0; }") (some (["slice.conv", "slice.type"], false))
  run_tac expectEqI (slTyD? "enum E { A }; typedef enum E (*RE)(void); typedef unsigned (*RU)(void); int f(void) { RE *p = 0; RU *q = p; return q != 0; }") (some (["slice.conv", "slice.type"], false))
  run_tac expectEqI (slTyD? "enum E { A }; typedef void (*FE)(enum E); int f(void) { FE *p = 0; FE *q = p; return q != 0; }") (some (["slice.type"], true))
  trivial

/-- Function types naming an enumerated type (E3-ii r3; `checkEnumFnSites`,
`slice.type`): Codex round 3's calls through a pointer converted between
a function type naming `enum E` and one naming its compatible type or
another `enum E` (a foreign `packed` or forward-declared `enum E` may be
compatible with both), a local pointer to a function taking an
enumerated parameter, and a declared function's callback parameter, are
refused; a direct call of a function with an enumerated parameter is in. -/
private def onlyEnumFn? (src : String) : Option Bool :=
  (slTy? src).map fun (ids, _) => !ids.isEmpty && ids.all (· == "slice.type")

theorem eii_enum_fn_sites : True := by
  run_tac expectEqI (onlyEnumFn? "enum E { V = 256 }; int f(enum E *); int run(void) { return ((int (*)(unsigned short *))f)(0); }") (some true)
  run_tac expectEqI (onlyEnumFn? "enum E { V = 256 }; int f(); int (*get_f(void))(); int run(int skip) { if (skip) return f(); int (*p)() = get_f(); int a = ((int (*)(enum E *))p)(0); return a + ((int (*)(unsigned short *))p)(0); }") (some true)
  run_tac expectEqI (onlyEnumFn? "enum E { A = 0 }; int f(enum E *); int run(void) { enum E { B = -1 }; return ((int (*)(enum E *))f)(0); }") (some true)
  run_tac expectEqI (onlyEnumFn? "enum E { A }; int g(enum E x) { return x; } int run(void) { int (*p)(enum E) = g; return p(A); }") (some true)
  run_tac expectEqI (onlyEnumFn? "enum E { A }; void reg(void (*cb)(enum E)); void h(enum E e) { (void)e; } int run(void) { reg(h); return 0; }") (some true)
  run_tac expectEqI (onlyEnumFn? "enum E { A }; typedef enum E (*R)(void); R pick(void); int run(void) { return pick() != 0; }") (some true)
  run_tac expectEqI (slTy? "enum E { A }; int g(enum E x) { return x; } int run(void) { return g(A); }") (some ([], true))
  run_tac expectEqI (slTy? "enum E { A }; int g(unsigned x) { return x != 0; } int run(void) { int (*p)(unsigned) = g; return p(A); }") (some ([], true))
  trivial

/-- A definition whose parameter's declared type differs from its merged
type's through an enumerated type (P1.2): `int g(enum E);` in a
block the definition `int g(unsigned x)` does not see leaves the merged
parameter `enum E`, and is refused (`slice.function`, `checkRedeclShape`),
as is the same through a pointer parameter and in a variadic
definition's named parameter; the same type declared twice, or a
file-scope `int g(unsigned);` before the definition, is in. -/
theorem eii_redecl_enum_param : True := by
  run_tac expectEqI ((slTy? "enum E { A }; enum F { B = 1 }; void declare_g(void) { \x65xtern int g(enum E); } int g(unsigned x) { return x != 0; } int run(void) { return ((int (*)(enum F))g)(B); }").map (·.1.eraseDups)) (some ["slice.function", "slice.type"])
  run_tac expectEqI ((slTy? "enum E { A }; void declare_g(void) { \x65xtern int g(enum E *); } int g(unsigned *x) { return x != 0; }").map (·.1)) (some ["slice.function"])
  run_tac expectEqI ((slTy? "enum E { A }; void declare_g(void) { \x65xtern int g(enum E, ...); } int g(unsigned x, ...) { return x != 0; }").map (·.1)) (some ["slice.function"])
  run_tac expectEqI (slTy? "enum E { A }; int g(enum E); int g(enum E x) { return x != 0; } int run(void) { return g(A); }") (some ([], true))
  run_tac expectEqI (slTy? "int g(unsigned); int g(unsigned x) { return x != 0; } int run(void) { return g(1); }") (some ([], true))
  trivial

/-- A definition returning a type holding an enumerated type, with a
declaration at block scope (P1.3): `enum E h(void);` in a block
before `unsigned h(void)` leaves the merged result `enum E`, refused
(`slice.function`); a file-scope declaration of the same type before the
definition, visible there, is in. -/
theorem eii_redecl_enum_ret : True := by
  run_tac expectEqI ((slTy? "enum E { A }; enum F { B = 1 }; void declare_h(void) { \x65xtern enum E h(void); } unsigned h(void) { return 1u; } int run(void) { return ((enum F (*)(void))h)() != 0; }").map (·.1.eraseDups)) (some ["slice.function", "slice.type"])
  run_tac expectEqI ((slTy? "enum E { A }; void declare_h(void) { \x65xtern enum E *h(void); } unsigned *h(void) { return 0; }").map (·.1)) (some ["slice.function"])
  run_tac expectEqI (slTy? "enum E { A }; enum E h(void); enum E h(void) { return A; } int run(void) { return h(); }") (some ([], true))
  run_tac expectEqI (slTy? "void declare_h(void) { \x65xtern unsigned h(void); } unsigned h(void) { return 1u; } int run(void) { return h() != 0; }") (some ([], true))
  trivial

/-! Codex round 2 on E3-ii. -/

/-- P1.1: a `static` definition's result, with another declaration: for
internal linkage the frontend composes the definition's visible type
preferring its own leaf (`static enum E h(void); static unsigned
h(void)` is defined at `unsigned (void)`), not the merged type's, so
`checkRedeclShape` refuses a result holding an enumerated type there
(`slice.function`); with the same type twice it is not refused for that,
nor is a `static` definition declared once. -/
theorem eii_redecl_enum_ret_static : True := by
  run_tac expectEqI ((slTy? "enum E { A }; enum F { B = 7 }; static enum E h(void); static unsigned h(void) { return 7u; } int run(void) { return ((enum F (*)(void))h)() == B; }").map (·.1.eraseDups)) (some ["slice.function", "slice.type"])
  run_tac expectEqI ((slTy? "enum E { A }; static enum E *h(void); static unsigned *h(void) { return 0; } int run(void) { return h() != 0; }").map (·.1)) (some ["slice.function"])
  run_tac expectEqI (slTy? "enum E { A }; static enum E h(void) { return A; } int run(void) { return h(); }") (some ([], true))
  run_tac expectEqI (slTy? "static unsigned h(void); static unsigned h(void) { return 7u; } int run(void) { return h() != 0; }") (some ([], true))
  trivial

/-- P3: `enumShape` through a parameter's function type (an enumerated
parameter or result of a callback parameter), and `enumHeld` past a
callback's first parameter. -/
theorem eii_redecl_enum_nested : True := by
  run_tac expectEqI ((slTy? "enum E { A }; void declare_g(void) { \x65xtern int g(void (*)(enum E)); } int g(void (*cb)(unsigned)) { return cb == 0; }").map (·.1.eraseDups)) (some ["slice.function", "slice.type"])
  run_tac expectEqI ((slTy? "enum E { A }; void declare_g(void) { \x65xtern int g(enum E (*)(void)); } int g(unsigned (*cb)(void)) { return cb == 0; }").map (·.1.eraseDups)) (some ["slice.function", "slice.type"])
  run_tac expectEqI (slTyD? "enum E { A }; typedef void (*FE)(int, enum E); typedef void (*FU)(int, unsigned); int f(void) { FE *p = 0; FU *q = p; return q != 0; }") (some (["slice.conv", "slice.type"], false))
  trivial

/-- P1.3: two complete enumerated types of one unit with the same tag and
constants and different compatible integer types (a block-scope `packed`
one) are refused (`checkEnumTwins`, `slice.type`), every pair of the
table; with the same compatible type, or different constants, they are
not. -/
theorem eii_enum_twins_unit : True := by
  run_tac expectEqI ((slTy? "enum E { V = 256 }; int f(void) { enum __attribute__((packed)) E { V = 256 }; return 0; }").map (·.1)) (some ["slice.type"])
  run_tac expectEqI (slTy? "enum E { V = 256 }; int f(void) { enum E { V = 256 }; return 0; }") (some ([], true))
  run_tac expectEqI (slTy? "enum E { V = 256 }; int f(void) { enum __attribute__((packed)) E { V = 255, W }; return 0; }") (some ([], true))
  -- Round 3 P3: past an unrelated leading entry, with the twin's
  -- constants in another order; a same-count control with one value
  -- changed, and one with one name changed, are not twins.
  run_tac expectEqI ((slTy? "enum Z { Q }; enum E { V = 256, U = 1 }; int f(void) { enum __attribute__((packed)) E { U = 1, V = 256 }; return 0; }").map (·.1)) (some ["slice.type"])
  run_tac expectEqI (slTy? "enum Z { Q }; enum E { V = 256, U = 1 }; int f(void) { enum __attribute__((packed)) E { V = 256, U = 2 }; return 0; }") (some ([], true))
  run_tac expectEqI (slTy? "enum Z { Q }; enum E { V = 256, U = 1 }; int f(void) { enum __attribute__((packed)) E { V = 256, T = 1 }; return 0; }") (some ([], true))
  trivial
