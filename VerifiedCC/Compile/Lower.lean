/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Error
import VerifiedCC.IR.Lc

/-!
# Lowering: the frontend's AST to `Lc`

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Lowering*).

`lower` is the only pass that may reject a unit: it first decides the
source predicates (`Slice1.check`, and `Bounds1` once lane A adds it) and
returns `rejected` with every reason; otherwise it must succeed
(`Lower.total`, in the design document). It is total by structural
recursion over the AST.

**PLACEHOLDER (lane A).** After the slice check, the body returns an
internal error. Lane A replaces it with the lowering.
-/

namespace VerifiedCC.Compile

open LeanCFrontend.Ast VerifiedCC.IR

/-- Lower one translation unit. -/
def lower (p : Program) : Except CompileError Lc.Unit :=
  let rs := Frontend.Slice1.check p
  if rs.isEmpty then
    -- PLACEHOLDER (lane A): the lowering itself.
    .error (.internal "lower" "the milestone-3 lowering is not implemented yet")
  else .error (.rejected rs)

end VerifiedCC.Compile
