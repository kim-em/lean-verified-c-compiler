/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.BitField

/-!
# Subobjects of an object

The subobject at a path of the frontend's initialisation steps
(`InitStep`), and the facts about an object type that its initialisation
needs. They are used by the initialisation of a declared automatic
object (`Step.initS`, `VerifiedCCSpec/C/Step.lean`) and of a compound
literal (`Red.litStart` and the rules after it, `VerifiedCCSpec/C/Expr.lean`).
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-- The offset and type of the subobject at `path` of an object of type
`ty`, with the unit's composite table `cs`: an element of an array
(C11 6.2.5p20, 6.5.2.1p2: element `i` is `i` elements' size from the
start), itself an array for an array of arrays (6.5.2.1p3: the path
`[i][j]` of `int a[2][3]` is the element `j` of the row `i`, `3 * i + j`
elements from the start), or a member of a structure or union, at
the offset its table entry gives (6.7.2.1p15, p16), and then a subobject
of that. A bit-field member is not a subobject here: its initialisation
is a bit-field write (`bfSubobject`, `Step.initStoreBF`, `Red.litStoreBF`). -/
def subobject (T : Target) (cs : Array Composite) : QualType → List SubobjectStep → Option (Nat × QualType)
  | ty, [] => some (0, ty)
  | .mk (.array q (.fixed n)) _ _, .element i :: rest =>
      if i < n then
        match objSize T cs q.ty, subobject T cs q rest with
        | some sz, some (o, t) => some (i * sz + o, t)
        | _, _ => none
      else none
  | .mk (.composite c) _ _, .member c' i :: rest =>
      if c' = c then
        match memberOf cs c i with
        | some mb => if mb.bitField.isNone then
            (subobject T cs mb.type rest).map fun (o, t) => (mb.offset + o, t) else none
        | none => none
      else none
  | _, _ => none

/-- The bit-field at the end of `path` in an object of type `ty`, as
`subobject` finds subobjects (an element, a member, then a subobject of
that), ending in a bit-field member: the offset of its structure or union
in the object and its layout, for a non-volatile member of an integer type
in a non-volatile object: none if the member, or any structure, union or
array along the path, is volatile-qualified (docs/C-SEMANTICS.md,
*Bit-fields*; a volatile bit-field has no rule). The initialisation of a
declared object (`Step.initStoreBF`, `Step.initZeroBF`) and of a compound
literal (`Red.litPickBF` to `Red.litZeroBF`) find their bit-fields so. -/
def bfSubobject (T : Target) (cs : Array Composite) : QualType → List SubobjectStep → Option (Nat × BitFieldLayout)
  | .mk (.composite c) qc _, [.member c' i] =>
      if c' = c ∧ qc.volatile = false then
        match memberOf cs c i with
        | some { bitField := some bf, type := .mk (.int _) q _, .. } => if q.volatile then none else some (0, bf)
        | _ => none
      else none
  | .mk (.array q (.fixed n)) qa _, .element i :: rest =>
      if i < n ∧ qa.volatile = false then
        match objSize T cs q.ty, bfSubobject T cs q rest with
        | some sz, some (o, bf) => some (i * sz + o, bf)
        | _, _ => none
      else none
  | .mk (.composite c) qc _, .member c' i :: rest =>
      if c' = c ∧ qc.volatile = false then
        match memberOf cs c i with
        | some mb => if mb.bitField = none then
            (bfSubobject T cs mb.type rest).map fun (o, bf) => (mb.offset + o, bf) else none
        | none => none
      else none
  | _, _ => none

/-- The object type `t` has a volatile-qualified part: it is volatile,
or an array (of arrays) of volatile elements (the frontend keeps an
array's qualifiers on its element type). The members of a structure or
union are not looked at: the slice has no volatile member
(`Slice.compositeOk`). -/
def hasVolatile : QualType → Bool
  | .mk t q _ => q.volatile || match t with
    | .array e _ => hasVolatile e
    | _ => false

/-- A structure or union, or an array of them, or of arrays of them, to
any depth (`Step.initAgg`). -/
def holdsComp : CType → Bool
  | .composite _ => true
  | .array (.mk t _ _) _ => holdsComp t
  | _ => false

/-- The object type `t` has a volatile-qualified part at any depth, with
the unit's composite table `cs`: it is volatile, or an array of elements
with one, or a structure or union with a member with one (C17 6.7.3p6;
`hasVolatile` does not look into members). A relation, as a structure's
members are found through the table. A compound literal with such a
part is outside the domain (`Red.litStart`, `Red.litStartAgg`). -/
inductive VolPart (cs : Array Composite) : QualType → Prop
  | qual {t q w} : q.volatile = true → VolPart cs (.mk t q w)
  | elem {e n q w} : VolPart cs e → VolPart cs (.mk (.array e n) q w)
  | member {c q w i mb} : memberOf cs c i = some mb → VolPart cs mb.type → VolPart cs (.mk (.composite c) q w)

/-- The object type `t` has a `const`-qualified part at any depth: it is
`const`, or an array of elements with one, or a structure or union with
a member with one. A compound literal of a structure or union type that
is not itself `const` but has such a part is outside the domain
(`Red.litStartAgg`: writability is tracked per block, not per
subobject). -/
inductive ConstPart (cs : Array Composite) : QualType → Prop
  | qual {t q w} : q.const = true → ConstPart cs (.mk t q w)
  | elem {e n q w} : ConstPart cs e → ConstPart cs (.mk (.array e n) q w)
  | member {c q w i mb} : memberOf cs c i = some mb → ConstPart cs mb.type → ConstPart cs (.mk (.composite c) q w)

/-- The object type `t` has a member, at any depth, that may be misplaced
for its type's alignment: a member (not a bit-field) whose offset, or
whose structure or union's alignment, its type's alignment (`objAlign`)
does not divide, as in a `packed` structure or union, or for a member
with its own `packed` attribute. An access to such a member need not be
aligned in every placement, which `Mem.Load` and `Mem.Store` require, so
a compound literal of a type with one is outside the domain
(`Red.litStartAgg`): stuck, where a later access to the member would
otherwise be undefined although GNU C defines it. -/
inductive MisalignedPart (T : Target) (cs : Array Composite) : QualType → Prop
  | here {c q w} {d : Composite} {i : Nat} {mb : Member} {al : Nat} : cs[c]? = some d → d.members[i]? = some mb →
      mb.bitField = none →
      objAlign T cs mb.type.ty = some al → (mb.offset % al ≠ 0 ∨ d.align % al ≠ 0) →
      MisalignedPart T cs (.mk (.composite c) q w)
  | elem {e n q w} : MisalignedPart T cs e → MisalignedPart T cs (.mk (.array e n) q w)
  | member {c q w i mb} : memberOf cs c i = some mb → MisalignedPart T cs mb.type →
      MisalignedPart T cs (.mk (.composite c) q w)

/-- The object type `t` holds, at any depth, a structure with a flexible
array member (C17 6.7.2.1p18; GNU C also lets such a structure be a
member or an element). The member's pointer, `((struct S){1}).a`, may be
formed although no element fits (accessing that element, or forming a
pointer one past it, is undefined: `.a + 1` is); the semantics' array
decay needs room for an element, so a compound literal
of such a type is outside the domain (`Red.litStartAgg`): stuck, not
undefined at that decay. -/
inductive FlexPart (cs : Array Composite) : QualType → Prop
  | here {c q w} {d : Composite} : cs[c]? = some d → d.hasFlexibleArray = true →
      FlexPart cs (.mk (.composite c) q w)
  | elem {e n q w} : FlexPart cs e → FlexPart cs (.mk (.array e n) q w)
  | member {c q w i mb} : memberOf cs c i = some mb → FlexPart cs mb.type → FlexPart cs (.mk (.composite c) q w)

/-- Two of an initialiser's stores have the same value expression, as the
frontend gives each element of a GNU range designator whose value has
no side effects (`[0 ... 1] = i`: a store per element, each reading `i`
again). GCC evaluates a range's value once. With the stores taken in
any order, a sibling's side effect (`[2] = ++i`) could fall between the
reads and give the elements different values, so a compound literal with
such stores is outside the domain (`Red.litStart`, `Red.litStartAgg`).
Two equal expressions written separately differ in their source
positions (`Expr.loc`). -/
def SharedValue (steps : List InitStep) : Prop :=
  ∃ (i j : Nat) (p q : Array SubobjectStep) (e : Ast.Expr),
    i ≠ j ∧ steps[i]? = some (InitStep.store p e) ∧ steps[j]? = some (InitStep.store q e)

/-- One of the stores assigns a GNU range designator's temporary: for a
range whose value has side effects (`[0 ... 1] = ++i`) the frontend
evaluates the value once into an unnamed local `__range.N` (a name with
a `.`, which no C identifier has), in the range's first store, which the
others read. With the stores taken in any order a later one could read
the temporary before it is assigned, so a compound literal with such a
store is outside the domain (`Red.litStart`, `Red.litStartAgg`), as the
intake refuses the temporary (`slice.range`). -/
def RangeTemp (steps : List InitStep) : Prop :=
  ∃ (i : Nat) (p : Array SubobjectStep) (t : String) (ty₁ : QualType) (cat₁ : Ast.ValueCat) (loc₁ : SrcPos)
    (rhs : Ast.Expr) (ty : QualType) (cat : Ast.ValueCat) (loc : SrcPos),
    steps[i]? = some (InitStep.store p (.mk (.assign (.mk (.var (.local t)) ty₁ cat₁ loc₁) rhs) ty cat loc)) ∧
    t.startsWith "__range." = true

/-- Whether byte `j` of an object of type `ty` is in the subobject of one
of the initialisation steps `steps` (a store, a zero step, or a string
step, which writes its whole array), or is a byte that a store or zero
step at a bit-field (`bfSubobject`) fills, every bit of it the field's
(`bfByteMask`: the step writes all of it, keeping no bit). The other
bytes are padding, bytes of the members of a union other than the one
initialised, or bytes of which a bit-field holds only some bits. -/
def stepsCover (T : Target) (cs : Array Composite) (ty : QualType) (steps : List InitStep) (j : Nat) : Bool :=
  steps.any fun
    | .store path _ | .zero path | .string path _ _ => match subobject T cs ty path.toList with
      | some (off, sty) => match objSize T cs sty.ty with
        | some n => decide (off ≤ j ∧ j < off + n)
        | none => false
      | none => match bfSubobject T cs ty path.toList with
        | some (off, bf) =>
          decide (off + bfCoverOff bf ≤ j ∧ j < off + bfCoverOff bf + bfCoverLen bf) &&
            bfByteMask bf (j - (off + bfCoverOff bf)) == 255
        | none => false

/-- An array of unknown size: a flexible array member (C17 6.7.2.1p18),
which has no elements to initialise. -/
def isFlexible : CType → Bool
  | .array _ .incomplete => true
  | _ => false

/-- The zero steps that a zero step at `path` over a subobject of type
`t` that holds a structure or union (`holdsComp`) is made of (6.7.9p10):
one for each element of an array; one for each member of a structure,
but for its unnamed bit-fields (6.7.9p9: they are no members to
initialise; their bits are padding) and a flexible array member (no
elements, 6.7.2.1p18); for a union, one for its first
named member (an unnamed bit-field is not one). A named bit-field
member's step has no subobject (`subobject`): it is a bit-field's zero
step (`bfSubobject`, `Red.litZeroBF`). -/
def zeroParts (cs : Array Composite) (path : Array SubobjectStep) : CType → List InitStep
  | .composite c => match cs[c]? with
    | some d =>
      let named := (List.range d.members.size).filter fun i => match d.members[i]? with
        | some mb => !(mb.name.isNone && mb.bitField.isSome) && !isFlexible mb.type.ty
        | none => false
      if d.isUnion then (named.take 1).map fun i => .zero (path.push (.member c i))
      else named.map fun i => .zero (path.push (.member c i))
    | none => []
  | .array _ (.fixed n) => (List.range n).map fun j => .zero (path.push (.element j))
  | _ => []

/-- The steps `steps` of a literal of type `ty` and size `n` are one
store, one string step, or one zero step over a scalar or an array of
them, that covers
every byte of the object (`stepsCover`): the initialisation is then one
step, whose order with others cannot be seen, so the literal may be
evaluated again in its object's lifetime (`Red.litStart`). -/
def oneStep (T : Target) (cs : Array Composite) (ty : QualType) (n : Nat) : List InitStep → Bool
  | [st] =>
    (match st with
      | .store _ _ | .string _ _ _ => true
      | .zero path => match subobject T cs ty path.toList with
        | some (_, sty) => !holdsComp sty.ty
        | none => false) && (List.range n).all (stepsCover T cs ty [st])
  | _ => false

end VerifiedCC.C
