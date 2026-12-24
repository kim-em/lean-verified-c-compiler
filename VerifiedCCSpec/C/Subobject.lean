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

open LeanCFrontend LeanCFrontend.Ast

/-- The offset and type of the subobject at `path` of an object of type
`ty`, with the unit's composite table `cs`: an element of an array
(C11 6.2.5p20, 6.5.2.1p2: element `i` is `i` elements' size from the
start), itself an array for an array of arrays (6.5.2.1p3: the path
`[i][j]` of `int a[2][3]` is the element `j` of the row `i`, `3 * i + j`
elements from the start), or a member of a structure or union, at
the offset its table entry gives (6.7.2.1p15, p16), and then a subobject
of that. A bit-field member is not a subobject here: its initialisation
is a bit-field write (`bfSubobject`, `Step.initStoreBF`, `Red.litStoreBF`). -/
def subobject (T : Target) (cs : Array Composite) (es : Array EnumInfo) : QualType → List SubobjectStep → Option (Nat × QualType)
  | ty, [] => some (0, ty)
  | .mk (.array q (.fixed n)) _ _, .element i :: rest =>
      if i < n then
        match objSize T cs es q.ty, subobject T cs es q rest with
        | some sz, some (o, t) => some (i * sz + o, t)
        | _, _ => none
      else none
  | .mk (.composite c) _ _, .member c' i :: rest =>
      if c' = c then
        match memberOf cs c i with
        | some mb => if mb.bitField.isNone then
            (subobject T cs es mb.type rest).map fun (o, t) => (mb.offset + o, t) else none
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
def bfSubobject (T : Target) (cs : Array Composite) (es : Array EnumInfo) : QualType → List SubobjectStep → Option (Nat × BitFieldLayout)
  | .mk (.composite c) qc _, [.member c' i] =>
      if c' = c ∧ qc.volatile = false then
        match memberOf cs c i with
        | some { bitField := some bf, type := .mk (.int _) q _, .. } => if q.volatile then none else some (0, bf)
        | _ => none
      else none
  | .mk (.array q (.fixed n)) qa _, .element i :: rest =>
      if i < n ∧ qa.volatile = false then
        match objSize T cs es q.ty, bfSubobject T cs es q rest with
        | some sz, some (o, bf) => some (i * sz + o, bf)
        | _, _ => none
      else none
  | .mk (.composite c) qc _, .member c' i :: rest =>
      if c' = c ∧ qc.volatile = false then
        match memberOf cs c i with
        | some mb => if mb.bitField = none then
            (bfSubobject T cs es mb.type rest).map fun (o, bf) => (mb.offset + o, bf) else none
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
with one (a qualifier specified for an array type qualifies its element
type, C17 6.7.3p10 (N1570's p9)), or a structure or union with a member
with one (the model's recursion; `hasVolatile` does not look into
members). A relation, as a structure's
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
inductive MisalignedPart (T : Target) (cs : Array Composite) (es : Array EnumInfo) : QualType → Prop
  | here {c q w} {d : Composite} {i : Nat} {mb : Member} {al : Nat} : cs[c]? = some d → d.members[i]? = some mb →
      mb.bitField = none →
      objAlign T cs es mb.type.ty = some al → (mb.offset % al ≠ 0 ∨ d.align % al ≠ 0) →
      MisalignedPart T cs es (.mk (.composite c) q w)
  | elem {e n q w} : MisalignedPart T cs es e → MisalignedPart T cs es (.mk (.array e n) q w)
  | member {c q w i mb} : memberOf cs c i = some mb → MisalignedPart T cs es mb.type →
      MisalignedPart T cs es (.mk (.composite c) q w)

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

/-- One of the stores assigns a GNU range designator's temporary: for a
range of more than one element whose value has side effects (`[0 ... 1]
= ++i`) or reads an object (`[0 ... 1] = i`, since lean-c-frontend's
decision 56) the frontend
evaluates each such expression leaf of the value at most once into an
unnamed local `__range.N` (a name with a `.`, which no C identifier has),
at the first surviving store of that leaf, if any (none when overrides
drop every store of that leaf, whatever stores of the range's other
leaves survive), which the leaf's later stores read. With the evaluations in any order a later one could read
the temporary before it is assigned, so a compound literal with such a
store is outside the domain (`Red.litStart`, `Red.litStartAgg`), as the
intake refuses the temporary (`slice.range`). -/
def RangeTemp (steps : List InitStep) : Prop :=
  ∃ (i : Nat) (p : Array SubobjectStep) (t : String) (ty₁ : QualType) (cat₁ : Ast.ValueCat) (loc₁ : SrcPos)
    (rhs : Ast.Expr) (ty : QualType) (cat : Ast.ValueCat) (loc : SrcPos),
    steps[i]? = some (InitStep.store p (.mk (.assign (.mk (.var (.local t)) ty₁ cat₁ loc₁) rhs) ty cat loc)) ∧
    t.startsWith "__range." = true

/-- Whether an initialiser's outermost node has the shape of the
frontend's implicit conversion as if by assignment (C17 6.7.9p11,
6.5.16.1p2: `assign`, `toBool` and the pointer conversions, not from a
cast). A conservative test of the shape: a value whose own elaboration
ends in such a node (a builtin's `_Bool` result, as
`__atomic_test_and_set`'s) matches too, and is guarded though its
initialisation converts nothing. That conversion
belongs to the initialisation, the write, and it can fail (the missing
value of a call, 6.9.1p12; a floating value out of the integer type's
range, 6.3.1.4p1), so a value with it is evaluated early only as the
head step, whose write may follow at once: evaluated behind
an earlier pending write, its conversion would fail at a point where no
C17 order converts it (`Step.initEarly`, `Red.litPick`; issue #812 splits
the conversion off). -/
def convAtWrite : Ast.Expr → Bool
  | .mk (.conv k _ false _ _) _ _ _ =>
    match k with
    | .assign | .toBool | .nullToPointer | .pointerToPointer | .intToPointer | .pointerToInt => true
    | _ => false
  | _ => false

/-- Whether byte `j` of an object of type `ty` is in the subobject of one
of the initialisation steps `steps` (a store, a zero step, or a string
step, which writes its whole array), or is a byte that a store or zero
step at a bit-field (`bfSubobject`) fills, every bit of it the field's
(`bfByteMask`: the step writes all of it, keeping no bit). The other
bytes are padding, bytes of the members of a union other than the one
initialised, or bytes of which a bit-field holds only some bits. -/
def stepsCover (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) (steps : List InitStep) (j : Nat) : Bool :=
  steps.any fun
    | .store path _ | .zero path | .string path _ _ => match subobject T cs es ty path.toList with
      | some (off, sty) => match objSize T cs es sty.ty with
        | some n => decide (off ≤ j ∧ j < off + n)
        | none => false
      | none => match bfSubobject T cs es ty path.toList with
        | some (off, bf) =>
          decide (off + bfCoverOff bf ≤ j ∧ j < off + bfCoverOff bf + bfCoverLen bf) &&
            bfByteMask bf (j - (off + bfCoverOff bf)) == 255
        | none => false

end VerifiedCC.C
