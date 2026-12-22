/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Layout

/-!
# Which `const` objects may be placed read-only

A `const` object's startup block is `object true` (C17 6.7.3p6 is judged
per bit, `C.Block.ConstAt`, docs/design/C17-PROFILE.md section 4.4), so
the C semantics lets a store change any bit of the block that is not
`const`. Placing an object in `.rodata` is sound only when every bit of
its bytes is `const`: each has a leaf (`C.Leaf`) and every leaf is
`const`. The first holds of every type C17 defines, but only for a
well-formed composite table, which nothing proves of the frontend's; so
the lowering asks `constCovered`, a check bounded by fuel that walks the
type and finds a leaf for every bit (`Proof/CStep/ConstCover.lean`
proves it sound), and places an object it does not accept in `.data`.

`constCovered` accepts a `const` object whose type is a scalar (an
atomic one included), an array of fixed length of accepted elements, or
a complete structure or union whose table entry gives its size and whose
members, but bit-fields, are accepted (a union needs a member that is
named or not a bit-field), to a depth of `constCoverFuel`. It refuses an
enumerated type (whose size `objSize` does not give).
-/

namespace VerifiedCC.Compile

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Every bit of the bytes of an object of type `t` has a leaf
(`C.Leaf`), as found by a walk of the type to depth `fuel`. -/
def coversB (T : Target) (cs : Array Composite) (es : Array EnumInfo) : Nat → QualType → Bool
  | 0, _ => false
  | f + 1, .mk (.composite c) _ _ =>
    match cs[c]? with
    | some d =>
      objSize T cs es (.composite c) == some d.size &&
        (!d.isUnion || d.members.any fun mb => mb.name.isSome || mb.bitField.isNone) &&
        d.members.all fun mb => mb.bitField.isSome || coversB T cs es f mb.type
    | none => false
  | f + 1, .mk (.array e (.fixed _)) _ _ => (objSize T cs es e.ty).isSome && coversB T cs es f e
  | _ + 1, .mk (.array _ _) _ _ => false
  | _ + 1, .mk ty _ _ => (objSize T cs es ty).isSome

/-- The depth to which `constCovered` walks a type. -/
def constCoverFuel : Nat := 256

/-- An object of type `t` is `const` (`C.constObj`) and every bit of its
bytes has a leaf (`coversB`): every bit is `const`, so the object may be
placed read-only. -/
def constCovered (T : Target) (cs : Array Composite) (es : Array EnumInfo) (t : QualType) : Bool :=
  constObj t && coversB T cs es constCoverFuel t

/-- **The shape of the volatile objects the lowering may admit**
(volatile part (c), c-2b-ii): a type whose array spine (arrays of fixed
length, to any depth within `fuel`) ends in a scalar of a
non-enumerated integer type (`.int`) or a pointer type. It looks at the spine and the scalar's constructor only,
not at qualifiers (it accepts a plain `int`; that the object has a
volatile part is `C.hasVolatile`'s, asked separately) nor at a
pointer's target. Every bit of such a type has a leaf whatever the
composite table (`Proof.Lower.VolWhole.hasLeaf_of_compat_volScope`), and
a declaration of another unit compatible with it that has a size has the
same spine, its scalars the same integer type, a compatible pointer type
(C17 6.7.6.1p2), or an enumerated type compatible with the integer (C17
6.7.2.2p4), so the
startup block of such an object with a volatile part is volatile
throughout (`Main.volsCoveredAt_of_volScope`). It refuses a structure or
union (with a volatile part or not: a volatile union whose members are
all unnamed bit-fields has bytes with no leaf), an array of unknown or
variable length, an enumerated, floating, complex or atomic scalar, and
a spine too long for `fuel`, which counts each array and the scalar (at
`constCoverFuel`, 256, at most 255 arrays). The lowering's gate on a
global with a volatile part (`Lower.global`) still refuses every one;
c-2c's gate is to admit one exactly when `volScopeB constCoverFuel`
accepts its type, and `Proof.Iface.global_volScope`, which holds
vacuously until then, is the one fact of the gate `Main.volsCovered`
reads. -/
def volScopeB : Nat → QualType → Bool
  | 0, _ => false
  | f + 1, .mk (.array e (.fixed _)) _ _ => volScopeB f e
  | _ + 1, .mk (.int _) _ _ => true
  | _ + 1, .mk (.pointer _) _ _ => true
  | _ + 1, _ => false

end VerifiedCC.Compile
