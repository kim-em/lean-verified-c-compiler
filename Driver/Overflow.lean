/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# Overflowing constant expressions, wherever they are

The frontend folds a constant expression whose signed arithmetic
overflows modulo `2 ^ width` and warns `const.overflow` (C17 6.6p4); the
driver refuses the unit on that warning, as the folded value hides the
overflow from the semantics. The elaborator drops the warnings of the
files it is told are system headers, except, in the pinned frontend,
`const.overflow` itself (`LeanCFrontend.Elab.reportedInSystemHeaders`,
lean-c-frontend#20), and the preprocessed text cannot
tell a system header from user code that claims to be one: GCC flags a
system macro expanded into user code as in a system header (`<stdbool.h>`'s
`true`), a `#line` can give user code a system header's name, and a line
marker written in the source (`# 7 "/usr/.../stdbool.h" 1 3 4`) is passed
through as if the header were entered (PR #53, reviews 2 and 3). So
there are two paths: a `const.overflow` the first elaboration reports,
from a system header too, refuses the unit at once; and the driver
elaborates the parsed unit a second time with no system headers
(`overflowIn`), which predates the exemption and does not rely on it,
reporting a `const.overflow` it finds or, after an error of its own,
that the check is incomplete. Together they refuse an overflow the
elaborator finds anywhere, system headers included. Both look only for
the elaborator's `const.overflow`: a `#if` or `#elif` condition is
evaluated by the preprocessor, which reports its overflow as
`cpp.if-overflow`, and the second pass is given the preprocessed text,
which no longer holds the condition.
None of the slice's glibc headers has one (`tests/run.sh`).

The second pass may also be stricter: an elaborator lenient with system
headers (the frontend first pinned let a header marked `#pragma GCC
system_header` take `sizeof (void)` under `-std=c17`) would, without that
leniency, stop at an error before it reaches, say, an initialiser that
overflows (PR #53, review 4). So the check fails closed: an error of the
second pass that the first did not report makes the check incomplete, and
the driver refuses the unit (unless the second pass also finds an
overflow, which `overflowIn` reports first: the unit is refused for
that). A real unit reaches this: under `-std=c17`
the pinned frontend's first pass allows in a system header, outside an `__extension__` region, some of the GNU
extensions that ISO C makes constraint violations (`gnuOk`), which the
second pass, with no system headers, refuses. Examples are `sizeof (void)`
and `sizeof` of a function type (C17 6.5.3.4p1; `expr.sizeof-incomplete`,
`expr.sizeof-function`), a `void` function's `return e;` with a `void` `e`
(6.8.6.4p1, lean-c-frontend#231; `stmt.return-value`), and a static
initialiser of a flexible array member (`init.flexible-member`). Such a
unit is incomplete, and the driver refuses it
(`tests/lean/DriverTests.lean`, `overflow_fail_closed`, which has each
of the four and an overflow beside `sizeof (void)`).
-/

namespace Driver.Overflow

open LeanCFrontend

/-- The outcome of the second elaboration. -/
inductive Outcome where
  /-- No overflow, and no error the first pass did not report. -/
  | clean
  /-- The elaborator reports a constant expression's overflow
  (`const.overflow`). -/
  | overflow (d : Diagnostic)
  /-- An error the first pass did not report: the unit depends on the
  leniency for system headers, so the check could not be completed. -/
  | incomplete (d : Diagnostic)

/-- The second elaboration of the preprocessed `text` of `file`, with no
file taken for a system header, against the diagnostics `first` of the
first: its first `const.overflow`, else its first error not in `first`. -/
def overflowIn (fo : Options) (file text : String) (first : Array Diagnostic) : Outcome :=
  let (tu, _, _) := Syntax.parseTextFull fo.dialect file text
  let ds := (Elab.elaborate fo {} tu).2
  match ds.find? (·.id == "const.overflow") with
  | some d => .overflow d
  | none =>
    match ds.find? (fun d => d.severity == .error && !first.contains d) with
    | some d => .incomplete d
    | none => .clean

end Driver.Overflow
