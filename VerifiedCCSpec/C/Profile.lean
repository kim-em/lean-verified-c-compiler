/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The profile of a translation unit

The C semantics is exactly as defined as C17 within an explicit profile
(decision 51; docs/C-SEMANTICS.md, *Linking*, *The profile of each
unit*; the design is docs/design/C17-PROFILE.md, section 3, PR #228). The profile names the choices C17 leaves
to the implementation that GCC makes selectable by flags: effective
types, `restrict`, contraction of floating expressions, the termination
of iteration statements, and signed overflow.

Each field has one constructor: the semantics supports exactly these
choices, and an unsupported one cannot be written. Each type's
documentation names the constructors planned for it; adding one is the
PR that adds the rules reading the field and the driver flag that
selects it. No rule reads the profile yet, since each field has one
value.
-/

namespace VerifiedCC.C

/-- Effective types (C17 6.5p6, p7). Planned: `effective`, 6.5p7
enforced (what GCC's `-fstrict-aliasing` assumes). -/
inductive Aliasing where
  /-- Not enforced: an object may be accessed through an lvalue of any
  type (docs/C-SEMANTICS.md, *Effective types*; GCC's
  `-fno-strict-aliasing`). -/
  | unchecked
  deriving DecidableEq, Repr, Inhabited

/-- `restrict` (C17 6.7.3.1). Planned: `enforced`, 6.7.3.1p4 (based-on
tracking, with decision 52's subobject provenance). -/
inductive Restrict where
  /-- Ignored: a `restrict`-qualified pointer is an ordinary pointer. -/
  | ignored
  deriving DecidableEq, Repr, Inhabited

/-- Contraction of floating expressions (C17 6.5p8, 7.12.2). Planned:
`within`, contraction within one expression (GCC's `-ffp-contract=on`
from GCC 14; GCC 11 to 13, the baseline's 11.5 among them, document
`on` as `off`).
GCC's `-ffp-contract=fast` permits more, contraction across statements
(`d = a * b; return d + c;`), which no planned value matches. -/
inductive FpContract where
  /-- None: every operation is rounded as written (`FP_CONTRACT` off,
  docs/PROFILE.md, *Floating point*). -/
  | off
  deriving DecidableEq, Repr, Inhabited

/-- Iteration statements that do not terminate (C17 6.8.5p6). Planned:
`assumed`, such a loop as 6.8.5p6 describes it may be assumed to
terminate. GCC's `-ffinite-loops` assumes more: that a loop with an exit
takes it eventually, whatever its controlling expression (`for (;;) {
if (!g) break; }` may be removed), which no planned value matches. -/
inductive LoopProgress where
  /-- Kept: an iteration statement that does not terminate diverges,
  whatever its controlling expression and body. -/
  | preserved
  deriving DecidableEq, Repr, Inhabited

/-- Signed integer overflow (C17 6.5p5). Planned: `wraps`, reduction
modulo `2 ^ N` of signed addition, subtraction and multiplication (GCC's
`-fwrapv`). Pointer arithmetic that wraps around the address space
(`-fwrapv-pointer`) is not this field's. -/
inductive SignedOverflow where
  /-- Undefined, as C17 has it (GCC's default, `-fno-wrapv`). -/
  | undefined
  deriving DecidableEq, Repr, Inhabited

/-- The profile of a translation unit: the choices that C17 leaves to the
implementation and that GCC makes selectable by flags. -/
structure Profile where
  aliasing : Aliasing
  restrict : Restrict
  fpContract : FpContract
  loops : LoopProgress
  overflow : SignedOverflow
  deriving DecidableEq, Repr, Inhabited

/-- The profile with today's choices, the only one there is. -/
def Profile.base : Profile :=
  { aliasing := .unchecked, restrict := .ignored, fpContract := .off, loops := .preserved,
    overflow := .undefined }

end VerifiedCC.C
