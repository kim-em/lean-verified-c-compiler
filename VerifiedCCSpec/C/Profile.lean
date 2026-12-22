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
of iteration statements, and signed overflow. It also records the
edition the unit is read under (`std`, decision 70(b)) and which
trailing array members are treated as flexible (`flexArrays`, GCC's
`-fstrict-flex-arrays`; docs/design/SUBOBJECT-PTR.md, section 3.8).

Each choice field has one constructor: the semantics supports exactly these
choices, and an unsupported one cannot be written. Each type's
documentation names the constructors planned for it; adding one is the
PR that adds the rules reading the field and the driver flag that
selects it. No rule reads the choice fields yet, since each has one
value; the edition `std` has two (decision 70(b)). `flexArrays` has
four; only the link's well-formedness reads it yet (`Linked.WF.flexLevel`,
one level per link), and the trailing-array rules come with slice S2a
of #1037.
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

/-- The C edition a unit is read under (decision 70(b);
docs/design/CHOICE-ORACLE.md, section 4). -/
inductive Std where
  /-- ISO/IEC 9899:1999 with its technical corrigenda (`-std=c99`,
  `-std=gnu99`, `-std=iso9899:1999`). -/
  | c99
  /-- ISO/IEC 9899:2011, and 9899:2018, which only corrects C11
  (`-std=c11`, `-std=c17` and their GNU and ISO forms, and no `-std`:
  the frontend's GNU17 default). docs/C-SEMANTICS.md cites C11 by its
  N1570 numbering, with the C17 differences it lists. -/
  | c17
  deriving DecidableEq, Repr, Inhabited

/-- The profile of a translation unit: the choices that C17 leaves to the
implementation and that GCC makes selectable by flags, and the edition
(`std`, decision 70(b)), and the trailing-array level (`flexArrays`).
`std` and `flexArrays` have no field default, so a structure literal
must give them; the derived `Inhabited` instance is not `Profile.base`
(its `std` is `.c99`, `Std`'s first constructor), and no rule reads
`default : Profile`. -/
structure Profile where
  aliasing : Aliasing
  restrict : Restrict
  fpContract : FpContract
  loops : LoopProgress
  overflow : SignedOverflow
  std : Std
  /-- Which trailing array members are flexible-like, GCC's
  `-fstrict-flex-arrays` levels: 0, every trailing array member; 1,
  those declared `[]`, `[0]` or `[1]`; 2, `[]` or `[0]`; 3, only `[]`.
  The default is 0, GCC's with no flag. Only `Linked.WF.flexLevel`
  reads it yet; the trailing-array rules come with slice S2a of #1037
  (docs/design/SUBOBJECT-PTR.md, section 3.8). -/
  flexArrays : Fin 4
  deriving DecidableEq, Repr, Inhabited

/-- The profile with today's choices at the edition `std`, at
trailing-array level 0 (GCC's default). -/
def Profile.ofStd (std : Std) : Profile :=
  { aliasing := .unchecked, restrict := .ignored, fpContract := .off, loops := .preserved,
    overflow := .undefined, std, flexArrays := 0 }

/-- The profile with today's choices at C11/17 (`Profile.ofStd .c17`), at
trailing-array level 0: what a unit compiled with neither `-std` nor
`-fstrict-flex-arrays` gets, and what `Main.srcOf` gives
a unit index past its list (`Linked.profile` is otherwise a supplied
function, defined at every index). -/
def Profile.base : Profile := Profile.ofStd .c17

end VerifiedCC.C
