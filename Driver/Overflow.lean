/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CFrontend.Frontend

/-!
# Overflowing constant expressions, wherever they are

The frontend folds a constant expression whose signed arithmetic
overflows modulo `2 ^ width` and warns `const.overflow` (C17 6.6p4); the
driver refuses the unit on that warning, as the folded value hides the
overflow from the semantics. The elaborator drops the warnings of the
files it is told are system headers, and the preprocessed text cannot
tell a system header from user code that claims to be one: GCC flags a
system macro expanded into user code as in a system header (`<stdbool.h>`'s
`true`), a `#line` can give user code a system header's name, and a line
marker written in the source (`# 7 "/usr/.../stdbool.h" 1 3 4`) is passed
through as if the header were entered (PR #53, reviews 2 and 3). So the
driver elaborates the parsed unit a second time with no system headers
(`overflowIn`) and refuses an overflow anywhere, system headers included.
None of the slice's glibc headers has one (`tests/run.sh`).
-/

namespace Driver.Overflow

open CFrontend

/-- The first `const.overflow` diagnostic of the preprocessed `text` of
`file`, elaborated with no file taken for a system header. -/
def overflowIn (fo : Options) (file text : String) : Option Diagnostic :=
  let (tu, _, _) := Syntax.parseTextFull fo.dialect file text
  (Elab.elaborate fo {} tu).2.find? (·.id == "const.overflow")

end Driver.Overflow
