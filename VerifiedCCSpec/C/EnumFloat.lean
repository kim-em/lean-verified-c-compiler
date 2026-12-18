/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Value

/-!
# Enumerated types and the floating types: helper definitions

The conversions between an enumerated type and a floating type
(docs/C-SEMANTICS.md, *Enumerated types and the floating types*). An
enumerated type is an integer type (C17 6.2.5p17) whose values are those
of its compatible integer type (6.7.2.2p4, GCC's choice, recorded by the
frontend as `EnumInfo.compatible`), so such a conversion is the one
between that integer type and the floating type (6.3.1.4): `Conv` on the
types `enumFltConvTys` gives, which `Red.convEnumFlt` takes and
`RedUB.enumFlt` makes undefined when it has no result. `Conv` itself
sees no enum table, so the enumerated type is replaced here, where the
unit's table is known.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- The compatible integer type of the enumerated type `e` of the enum
table `es` (C17 6.7.2.2p4; `EnumInfo.compatible`, GCC's choice, or a C23
fixed underlying type), if the type is complete. An incomplete one (a GNU
forward declaration `enum e;`) has none: a conversion to it is refused
by GCC ("conversion to incomplete type"), and its compatible type is not
yet known. -/
def enumCompat (es : Array EnumInfo) (e : Nat) : Option IntKind :=
  match es[e]? with
  | some i => if i.complete then some i.compatible else none
  | none => none

/-- The source and destination types of a conversion from type `src` to
type `dst` between an enumerated type and a floating type, the
enumerated type replaced by its compatible integer type (`enumCompat`):
`enum E` to `double` is `unsigned int` to `double` for an `enum E`
compatible with `unsigned int`, and `double _Complex` to `enum E` is
`double _Complex` to `unsigned int` (a complex type is a floating type,
C17 6.2.5p11; 6.3.1.7). None for any other pair of types, and for
an incomplete enumerated type. -/
def enumFltConvTys (es : Array EnumInfo) (src dst : CType) : Option (CType × CType) :=
  match src, dst with
  | .enum e, .float fk => (enumCompat es e).map fun k => (.int k, .float fk)
  | .float fk, .enum e => (enumCompat es e).map fun k => (.float fk, .int k)
  -- The complex types, floating types too (6.2.5p11; 6.3.1.7):
  -- docs/C-SEMANTICS.md, *Complex types*.
  | .enum e, .complex fk => (enumCompat es e).map fun k => (.int k, .complex fk)
  | .complex fk, .enum e => (enumCompat es e).map fun k => (.complex fk, .int k)
  | _, _ => none

end VerifiedCC.C
