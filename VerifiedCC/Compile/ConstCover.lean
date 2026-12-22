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
def coversB (T : Target) (cs : Array Composite) : Nat → QualType → Bool
  | 0, _ => false
  | f + 1, .mk (.composite c) _ _ =>
    match cs[c]? with
    | some d =>
      objSize T cs (.composite c) == some d.size &&
        (!d.isUnion || d.members.any fun mb => mb.name.isSome || mb.bitField.isNone) &&
        d.members.all fun mb => mb.bitField.isSome || coversB T cs f mb.type
    | none => false
  | f + 1, .mk (.array e (.fixed _)) _ _ => (objSize T cs e.ty).isSome && coversB T cs f e
  | _ + 1, .mk (.array _ _) _ _ => false
  | _ + 1, .mk ty _ _ => (objSize T cs ty).isSome

/-- The depth to which `constCovered` walks a type. -/
def constCoverFuel : Nat := 256

/-- An object of type `t` is `const` (`C.constObj`) and every bit of its
bytes has a leaf (`coversB`): every bit is `const`, so the object may be
placed read-only. -/
def constCovered (T : Target) (cs : Array Composite) (t : QualType) : Bool :=
  constObj t && coversB T cs constCoverFuel t

/-- **The volatile objects the lowering may admit** (volatile part (c),
c-2b-ii): a type whose volatile part is a scalar of an integer or a
pointer type, or an array of fixed length of such types, to a depth of
`fuel`. Its every bit has a leaf whatever the composite table
(`Proof.Lower.VolWhole.volatileAt_of_volScope`), and a declaration of
another unit compatible with it is of the same shape, so the startup
block of such an object is volatile throughout (`Main.volsCovered`). It
refuses a structure or union (with a volatile part or not: a volatile
union whose members are all unnamed bit-fields has bytes with no leaf),
an array of unknown or variable length, an enumerated, floating, complex
or atomic type, and a nesting deeper than `fuel`. The lowering's gate on
a global with a volatile part (`Lower.global`, `C.hasVolatile`) asks this
of its type at `constCoverFuel` (`Proof.Iface.global_volScope`). -/
def volScopeB : Nat → QualType → Bool
  | 0, _ => false
  | f + 1, .mk (.array e (.fixed _)) _ _ => volScopeB f e
  | _ + 1, .mk (.int _) _ _ => true
  | _ + 1, .mk (.pointer _) _ _ => true
  | _ + 1, _ => false

end VerifiedCC.Compile
