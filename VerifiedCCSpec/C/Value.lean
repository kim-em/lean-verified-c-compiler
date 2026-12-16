/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import VerifiedCCSpec.C.Float
import VerifiedCCSpec.C.Complex
import VerifiedCCSpec.C.SmallGaps
import CFrontend.Ast.Program

/-!
# Types, integer arithmetic, conversions and ABI values

The pieces of the C semantics that depend on types: the scalar types of
the first slice (the integer types and pointers), their sizes, alignments
and memory chunks (from the frontend's `Target` record, never recomputed
here: lean-c-frontend `docs/INTERFACE.md`), the integer operators with
their undefined cases, the conversions of C11 6.3, and the translation of
values to and from the ABI-level values that cross the boundary with the
environment (`docs/C-SEMANTICS.md`, *Values*, *Integers*, *Conversions*,
*Events*).
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-! ### Scalar types -/

/-- The size in bytes of a scalar type of the slice. -/
def scalarSize (T : Target) : CType → Option Nat
  | .int k => some (T.intLayout k).size
  | .pointer _ => some T.pointer.size
  | .float k => (fltFmt T k).map fun _ => (T.floatLayout k).size
  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).size
  -- C23 `nullptr_t`: the size of a pointer to a character type (C23 7.21.2).
  | .nullptr => some T.pointer.size
  | _ => none

/-- The alignment in bytes of a scalar type of the slice. -/
def scalarAlign (T : Target) : CType → Option Nat
  | .int k => some (T.intLayout k).align
  | .pointer _ => some T.pointer.align
  | .float k => (fltFmt T k).map fun _ => (T.floatLayout k).align
  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).align
  -- C23 `nullptr_t`: the alignment of a pointer to a character type (C23 7.21.2).
  | .nullptr => some T.pointer.align
  | _ => none

/-- The size in bytes of an object type of the slice: a scalar, or a
one-dimensional array of a fixed number of scalars (C11 6.2.5p20: `n`
contiguous elements). -/
def sizeOf (T : Target) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (scalarSize T t).map (n * ·)
  | t => scalarSize T t

/-- The alignment of an object type of the slice (an array's is its
element type's). -/
def alignOf (T : Target) : CType → Option Nat
  | .array (.mk t _ _) (.fixed _) => scalarAlign T t
  | t => scalarAlign T t

/-! ### Structures and unions

The layout of a structure or union is its unit's composite table entry
(lean-c-frontend `docs/AST.md`, *The composite table*: sizes, alignments
and member offsets computed by the frontend under the System V x86-64
rules, never recomputed here). Composite types name their entry by
index, so the functions below take the unit's table (`Linked.comps`). -/

/-- The size of the structure or union at entry `c` of the table `cs`,
once it is complete. -/
def compSize (cs : Array Composite) (c : CompositeId) : Option Nat :=
  match cs[c]? with
  | some d => if d.complete then some d.size else none
  | none => none

/-- The alignment of the structure or union at entry `c` of `cs`, once it
is complete. -/
def compAlign (cs : Array Composite) (c : CompositeId) : Option Nat :=
  match cs[c]? with
  | some d => if d.complete then some d.align else none
  | none => none

/-- Member `i` of the structure or union at entry `c` of `cs`. -/
def memberOf (cs : Array Composite) (c : CompositeId) (i : Nat) : Option Member :=
  match cs[c]? with
  | some d => d.members[i]?
  | none => none

/-- The size in bytes of an object type, with the unit's composite table
`cs`: a scalar, a complete structure or union, or an array of a fixed
number `n` of elements of an object type, which is `n` times the
element's size (C11 6.2.5p20: `n` contiguous elements, with no padding
between them, 6.5.3.4p6: `sizeof a / sizeof a[0]` is the number of
elements). The element may itself be an array (6.7.6.2p3: `int a[2][3]`
is an array of two arrays of three `int`s), to any depth. It is `sizeOf`
on the types without structures and unions that `sizeOf` gives a size
(`Proof.CStep.objSize_of_sizeOf`). -/
def objSize (T : Target) (cs : Array Composite) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (objSize T cs t).map (n * ·)
  | .composite c => compSize cs c
  | t => scalarSize T t

/-- The alignment of an object type, with the unit's composite table: an
array's is its element type's, to any depth (C11 6.2.5p20, 6.7.6.2p3;
System V AMD64 ABI §3.1.2: "an array uses the same alignment as its
elements"). -/
def objAlign (T : Target) (cs : Array Composite) : CType → Option Nat
  | .array (.mk t _ _) (.fixed _) => objAlign T cs t
  | .composite c => compAlign cs c
  | t => scalarAlign T t

/-- The memory chunk an object of this type is accessed with. -/
def chunkOf (T : Target) : CType → Option Chunk
  | .int .bool => some .bool
  | .int k => some (.int (T.intLayout k).size (T.isSigned k))
  | .pointer (.mk (.function _) _ _) => some .fnPtr
  | .pointer _ => some .ptr
  | .float k => (fltFmt T k).map .flt
  | .complex k => (cplxFmt T k).map .cplx
  | _ => none

/-! ### Type compatibility (C11 6.2.7)

Types are compared as C compares them: by their meaning, never by the
typedef names they were written with (`QualType.written` is spelling
metadata, lean-c-frontend `docs/AST.md`), and with their qualifiers. The
frontend's `QualType.same` is `partial`, so it cannot be unfolded in the
definitions; this is a total, structural version of the relation C
actually asks for between declarations and calls, compatibility. -/

/-- A type that the default argument promotions change (C11 6.5.2.2p6):
the integer types of rank below `int`, and `float`. An enumerated type
counts as changed (its compatible type is not known here). -/
def promoChanges : CType → Bool
  | .int .bool | .int .char | .int .schar | .int .uchar | .int .short | .int .ushort => true
  | .float .float | .enum _ => true
  | _ => false

mutual
/-- Compatible unqualified types (C11 6.2.7p1, 6.7.2p5: `int` and
`signed int` are one type; 6.7.6.1p2: pointers to compatible types with
identical qualifiers; 6.7.6.2p6: arrays of compatible element types whose
lengths, if both known, agree; 6.7.6.3p15: functions). Structures,
unions and enumerations are compared by their entry in the table, which
is exact within one translation unit. Across units, the entries are the
units' own, structures and unions are compared member by member
(`tyCompatIn`, `compMatch`, `Linked.CompatTy`), and enumerated types by
their constants (`enumMatch`, `Linked.enumRel`). An enumerated type is
not compatible here with its compatible integer type (C11 6.7.2.2p4
makes them compatible): a restriction, as enumerated types have no
values yet (docs/C-SEMANTICS.md, *Restrictions*). -/
def tyCompat : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => a == b
  | .enum a, .enum b => a == b
  | .float a, .float b => a == b
  | .complex a, .complex b => a == b
  | .pointer a, .pointer b => qtCompat a b
  | .array a n, .array b n' => qtCompat a b && (n == n' || n == .incomplete || n' == .incomplete)
  | .function f, .function g => funCompat f g
  | .composite a, .composite b => a == b
  | .nullptr, .nullptr => true
  | _, _ => false
  termination_by structural t => t

/-- Compatible qualified types: identically qualified versions of
compatible types (C11 6.7.3p10). The typedef name is ignored. -/
def qtCompat : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => q == q' && tyCompat t t'
  termination_by structural q => q

/-- Compatible function types (C11 6.7.6.3p15): compatible return types;
if both have prototypes, the same number of parameters, compatible
(unqualified, 6.7.6.3p15) parameter types and the same use of the
ellipsis; if only one has, it has no ellipsis and no parameter type that
the default argument promotions change. (For a K&R definition,
6.7.6.3p15 also compares the prototype's parameters with the
definition's; a call checks this with `ArgsOK`.) -/
def funCompat : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    qtCompat r r' &&
      (if p && p' then v == v' && paramsCompat ps ps'
       else if p then !v && ps.all (fun q => !promoChanges q.ty)
       else if p' then !v' && ps'.all (fun q => !promoChanges q.ty)
       else true)
  termination_by structural f => f

/-- Parameter lists, pairwise, as unqualified types. -/
def paramsCompat : List QualType → List QualType → Bool
  | [], [] => true
  | .mk t _ _ :: qs, .mk t' _ _ :: qs' => tyCompat t t' && paramsCompat qs qs'
  | _, _ => false
  termination_by structural qs => qs
end

mutual
/-- `tyCompat` across translation units (C11 6.2.7p1): structures and
unions, whose table entries are the units' own, are compared through a
relation `R` between the entries of the two units' composite tables, which
`Linked.CompatBy` asks to relate only member-by-member compatible
entries (`compMatch`), and enumerated types through the relation `E`
between the entries of their enum tables (`Linked.enumRel`: by their
constants, `enumMatch`). Otherwise as `tyCompat`. -/
def tyCompatIn (R E : Nat → Nat → Bool) : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => a == b
  | .enum a, .enum b => E a b
  | .float a, .float b => a == b
  | .complex a, .complex b => a == b
  | .pointer a, .pointer b => qtCompatIn R E a b
  | .array a n, .array b n' => qtCompatIn R E a b && (n == n' || n == .incomplete || n' == .incomplete)
  | .function f, .function g => funCompatIn R E f g
  | .composite a, .composite b => R a b
  | .nullptr, .nullptr => true
  | _, _ => false
  termination_by structural t => t

/-- `qtCompat` across units. -/
def qtCompatIn (R E : Nat → Nat → Bool) : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => q == q' && tyCompatIn R E t t'
  termination_by structural q => q

/-- `funCompat` across units. -/
def funCompatIn (R E : Nat → Nat → Bool) : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    qtCompatIn R E r r' &&
      (if p && p' then v == v' && paramsCompatIn R E ps ps'
       else if p then !v && ps.all (fun q => !promoChanges q.ty)
       else if p' then !v' && ps'.all (fun q => !promoChanges q.ty)
       else true)
  termination_by structural f => f

/-- `paramsCompat` across units. -/
def paramsCompatIn (R E : Nat → Nat → Bool) : List QualType → List QualType → Bool
  | [], [] => true
  | .mk t _ _ :: qs, .mk t' _ _ :: qs' => tyCompatIn R E t t' && paramsCompatIn R E qs qs'
  | _, _ => false
  termination_by structural qs => qs
end

/-- Entries `c` and `c'` of two units' tables are compatible structure or
union types (C11 6.2.7p1), given the relation `R` for the entries their
members name (and `E` for the enumerated types they name): the same tag (or none for both) and kind; and, if both are
complete, the same members in the same order (for unions too, which C
lets list them in any order: a restriction, so that two declarations of
one union are compared in time linear in its members), with the same
names, bit-field layouts and compatible types, and the same layout
(offsets, sizes, alignments, packing: which compatible types have on one
target). An incomplete entry is compatible with any of its tag and kind
(6.2.7p1: the further requirements are of types completed in both). -/
def compMatch (R E : Nat → Nat → Bool) (c c' : Composite) : Bool :=
  c.tag == c'.tag && c.isUnion == c'.isUnion &&
    (!(c.complete && c'.complete) ||
      (c.size == c'.size && c.align == c'.align && c.packed == c'.packed &&
        c.hasFlexibleArray == c'.hasFlexibleArray && c.members.size == c'.members.size &&
        (c.members.toList.zip c'.members.toList).all fun mm =>
          mm.1.name == mm.2.name && mm.1.offset == mm.2.offset && mm.1.bitField == mm.2.bitField &&
            mm.1.align == mm.2.align && qtCompatIn R E mm.1.type mm.2.type))

/-- `v` is a value of the integer type `k` (C11 6.2.5, 6.2.6.2). -/
def InRange (T : Target) (k : IntKind) (v : Int) : Prop := T.intMin k ≤ v ∧ v ≤ (T.intMax k : Int)

instance (T : Target) (k : IntKind) (v : Int) : Decidable (InRange T k v) := by
  unfold InRange; infer_instance

/-! ### Integer arithmetic

`ArithKind.signed w` and `.unsigned w` are the frontend's: the operation
is performed in that type, the operands already converted to it. `none`
means the operation is undefined. -/

/-- `x` fits a signed type of width `w`. -/
def FitsSigned (w : Nat) (x : Int) : Prop := -(2 ^ (w - 1) : Int) ≤ x ∧ x < 2 ^ (w - 1)

instance (w : Nat) (x : Int) : Decidable (FitsSigned w x) := by unfold FitsSigned; infer_instance

/-- Reduction modulo `2 ^ w` (C11 6.2.5p9: unsigned arithmetic cannot
overflow). -/
def wrapU (w : Nat) (x : Int) : Int := x % (2 ^ w : Int)

/-- The two's-complement reading of `x` modulo `2 ^ w`. -/
def wrapS (w : Nat) (x : Int) : Int := (BitVec.ofInt w x).toInt

/-- A signed result: defined only if representable (C11 6.5p5: an
exceptional condition, a result not in the range of representable
values, is undefined). -/
def checkS (w : Nat) (x : Int) : Option Int := if FitsSigned w x then some x else none

/-- The integer operators, in arithmetic `signed w` (`signed = true`) or
`unsigned w`. For shifts `b` is the right operand, of its own promoted
type. Undefined cases:
* signed overflow of `+`, `-`, `*` (C11 6.5p5);
* division or remainder by zero (6.5.5p5);
* a signed quotient that is not representable (`INT_MIN / -1`), which
  makes `%` undefined too (6.5.5p6);
* a shift by a negative amount or by at least the width (6.5.7p3);
* a left shift of a negative signed value, or one whose result is not
  representable (6.5.7p4).
Signed division truncates toward zero (6.5.5p6). A right shift of a
negative signed value is implementation-defined (6.5.7p5); the semantics
fixes an arithmetic shift (docs/C-SEMANTICS.md,
*Implementation-defined behaviour*). Bitwise operators act on the
two's-complement representation (6.2.6.2p2; every C23 integer type is
two's complement, and every type of the target is). -/
def intArith (op : ArithOp) (signed : Bool) (w : Nat) (a b : Int) : Option Int :=
  let bit (f : BitVec w → BitVec w → BitVec w) : Int :=
    let r := f (BitVec.ofInt w a) (BitVec.ofInt w b)
    if signed then r.toInt else r.toNat
  match op with
  | .add => if signed then checkS w (a + b) else some (wrapU w (a + b))
  | .sub => if signed then checkS w (a - b) else some (wrapU w (a - b))
  | .mul => if signed then checkS w (a * b) else some (wrapU w (a * b))
  | .div => if b = 0 then none else if signed then checkS w (a.tdiv b) else some (a / b)
  | .rem => if b = 0 then none else
      if signed then (if FitsSigned w (a.tdiv b) then some (a.tmod b) else none) else some (a % b)
  | .shl => if b < 0 ∨ (w : Int) ≤ b then none else
      if signed then (if a < 0 then none else checkS w (a * 2 ^ b.toNat))
      else some (wrapU w (a * 2 ^ b.toNat))
  | .shr => if b < 0 ∨ (w : Int) ≤ b then none else some (a / 2 ^ b.toNat)
  | .bitAnd => some (bit (· &&& ·))
  | .bitXor => some (bit (· ^^^ ·))
  | .bitOr => some (bit (· ||| ·))

/-- The arithmetic of an integer `ArithKind`: signedness and width. -/
def arithIntOf : ArithKind → Option (Bool × Nat)
  | .signed w => some (true, w)
  | .unsigned w => some (false, w)
  | _ => none

/-- Unary minus and complement (C11 6.5.3.3p3–4). Negating the most
negative signed value overflows (6.5p5). -/
def intUnary (op : UnaryArith) (signed : Bool) (w : Nat) (a : Int) : Option Int :=
  match op with
  | .neg => if signed then checkS w (-a) else some (wrapU w (-a))
  | .bitNot => let r := ~~~(BitVec.ofInt w a); some (if signed then r.toInt else r.toNat)

/-- A comparison of two numbers (C11 6.5.8p6, 6.5.9p3). -/
def cmpNum (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b) | .gt => decide (b < a) | .le => decide (a ≤ b) | .ge => decide (b ≤ a)
  | .eq => decide (a = b) | .ne => decide (a ≠ b)

/-- Integer-to-integer conversion (C11 6.3.1.2, 6.3.1.3): to `_Bool`,
nonzero is 1; to an unsigned type, reduction modulo `2 ^ N` (6.3.1.3p2);
to a signed type, the value if representable, otherwise
implementation-defined (6.3.1.3p3), which the semantics fixes as
reduction modulo `2 ^ N` into the type's range (docs/C-SEMANTICS.md,
*Implementation-defined behaviour*). -/
def convInt (T : Target) (k : IntKind) (v : Int) : Int :=
  if k = .bool then (if v = 0 then 0 else 1)
  else if T.isSigned k then wrapS (T.intWidth k) v
  else wrapU (T.intWidth k) v

/-! ### Integer builtins (GCC; milestone 4)

The byte swap and bit counts of GCC's builtins (`__builtin_bswap16/32/64`,
`__builtin_clz`, `__builtin_ctz`, `__builtin_popcount` and their `l` and
`ll` variants; docs/C-SEMANTICS.md, *Builtins*). The frontend converts
the operand to the unsigned type of the builtin's width `w`, in bits
(lean-c-frontend `docs/AST.md`, *Builtins*), so `BitVec.ofInt w a` is the
operand's bits. The counts are Lean core's `BitVec.clz`, `BitVec.ctz`
and `BitVec.cpop`; `clz` and `ctz` of zero are undefined (GCC's manual),
so they have no value there. -/

/-- The `n` low bytes of `x` in reverse order: the lowest byte becomes
the highest. -/
def byteSwap : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 256 * 256 ^ n + byteSwap n (x / 256)

/-- The byte swaps and bit counts at the widths of this slice's fixed-width
set: 16, 32 and 64 bits for a byte swap, 32 and 64 for a count (the
widths the frontend gives `__builtin_bswap16/32/64` and the `clz`, `ctz`
and `popcount` forms). Others, such as `__builtin_bswap128` or the
generic `__builtin_clzg`, are outside the slice. `kidsOf` and
`NodeInSlice` use it, so a node at another width is stuck, not
undefined. -/
def bitWidthOk : Builtin → Bool
  | .bswap w => w == 16 || w == 32 || w == 64
  | .clz w | .ctz w | .popcount w => w == 32 || w == 64
  | _ => false

/-- The value of a byte-swap or bit-count builtin on the operand `a`;
none for zero under `clz` and `ctz` (undefined), for a width the
frontend does not give, and for every other builtin. -/
def bitBuiltin (b : Builtin) (a : Int) : Option Int :=
  match b with
  | .bswap w => if w = 16 ∨ w = 32 ∨ w = 64 then some (byteSwap (w / 8) (BitVec.ofInt w a).toNat) else none
  | .clz w => if (w = 32 ∨ w = 64) ∧ BitVec.ofInt w a ≠ 0 then some (BitVec.ofInt w a).clz.toNat else none
  | .ctz w => if (w = 32 ∨ w = 64) ∧ BitVec.ofInt w a ≠ 0 then some (BitVec.ofInt w a).ctz.toNat else none
  | .popcount w => if w = 32 ∨ w = 64 then some (BitVec.ofInt w a).cpop.toNat else none
  | _ => none

/-- The infinitely precise result of an overflow-checking builtin
(`__builtin_add_overflow`, `sub`, `mul`; GCC's manual, *Integer Overflow
Builtins*): the operation on the operands' values as mathematical
integers. -/
def ovfOp : OverflowOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-! ### Truth values -/

/-- The truth value of a scalar used as a condition, or as an operand of
`!`, `&&`, `||`, `?:` (C11 6.8.4.1p2, 6.8.5p4, 6.5.3.3p5, 6.5.13p3,
6.5.14p3, 6.5.15p4): whether it compares unequal to 0. Using an
indeterminate value, or a pointer to a dead object (C11 6.2.4p2), has no
truth value (undefined). -/
def truth (m : Mem) : Val → Option Bool
  | .int v => some (v != 0)
  | .ptr p => m.ptrTruth (m.norm p)
  | v@(.f32 _) | v@(.f64 _) => fltTruth v
  | v@(.c32 _ _) | v@(.c64 _ _) => cplxTruth v
  | _ => none

/-! ### Conversions (C11 6.3) -/

/-- A scalar type of the slice: an integer type, a pointer type, a
floating type with values (`float`, `double`; not `long double`), or a
complex type with values (C11 6.2.5p21: the arithmetic types are scalar
types). -/
def IsScalar (T : Target) : CType → Prop
  | .int _ | .pointer _ => True
  | .float k => (fltFmt T k).isSome
  | .complex k => (cplxFmt T k).isSome
  | _ => False

/-- The element type of an array, through arrays of arrays at any depth
and of any length (`int` for `int [2][3]` and for `int [][3]`): an
array's alignment is its element's (System V AMD64 ABI §3.1.2), also
when its length is unknown; any other type itself. -/
def arrayBase : CType → CType
  | .array (.mk t _ _) _ => arrayBase t
  | t => t

/-- The alignment a pointer to `q` must have (C11 6.3.2.3p7): that of an
object type of the slice, an array's its element's at any depth
(`arrayBase`: a pointer to `int [2][3]`, or to `int []`, must be aligned
for `int`); 1 for
the types without one here (`void`, a function type, the types of later
slices), which asks nothing. -/
def ptrAlign (T : Target) (q : QualType) : Nat := (alignOf T (arrayBase q.ty)).getD 1

/-- A pointer to (qualified or unqualified) `void`. -/
def fromVoidPtr : CType → Bool
  | .pointer (.mk .void _ _) => true
  | _ => false

/-- The conversions of the slice, as the frontend tags them
(`ConvKind`), from type `src` to type `dst`: `Conv T m k src dst v m' v'`.
Lvalue conversion and the decays are not value conversions; the
expression rules handle them. -/
inductive Conv (T : Target) (m : Mem) : ConvKind → CType → CType → Val → Mem → Val → Prop
  /-- Integer to integer (promotions, usual arithmetic conversions,
  default argument promotions, conversion as if by assignment, casts). -/
  | int {k src dst k₁ k₂ v} : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨
      k = .assign ∨ k = .cast → src = .int k₁ → dst = .int k₂ →
      Conv T m k src dst (.int v) m (.int (convInt T k₂ v))
  /-- A scalar to `_Bool` (C11 6.3.1.2): 0 if it compares equal to 0. -/
  | toBool {src dst v t} : truth m v = some t → Conv T m .toBool src dst v m (.int (if t then 1 else 0))
  /-- A null pointer constant to a pointer type (C11 6.3.2.3p3). -/
  | nullInt {src dst} : Conv T m .nullToPointer src dst (.int 0) m (.ptr (.addr 0))
  | nullPtr {src dst p} : Conv T m .nullToPointer src dst (.ptr p) m (.ptr p)
  /-- Pointer to integer (C11 6.3.2.3p6), exposing the provenance (TS
  6010). A result that is not representable in the integer type is
  undefined (6.3.2.3p6), so there is no rule for it; neither is there one
  for a pointer to a dead object (6.2.4p2). -/
  | ptrToInt {src dst k p m' a} : dst = .int k → m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a →
      InRange T k a.toNat → Conv T m .pointerToInt src dst (.ptr p) m' (.int a.toNat)
  /-- Integer to pointer to an object type (C11 6.3.2.3p5,
  implementation-defined; TS 6010 PNVI-ae-udi): the integer's 64-bit
  pattern, with the provenance `Mem.IntToPtr` gives it. -/
  | intToPtr {src dst q v p} : dst = .pointer q → (∀ f, q.ty ≠ .function f) → m.IntToPtr (BitVec.ofInt 64 v) p →
      Conv T m .intToPointer src dst (.int v) m.bumpAmb (.ptr p)
  /-- Integer to pointer to a function type (C11 6.3.2.3p5,
  implementation-defined): the function exposed at that address
  (`Mem.IntToFunPtr`). -/
  | intToFunPtr {src dst q f v p} : dst = .pointer q → q.ty = .function f →
      m.IntToFunPtr (BitVec.ofInt 64 v) p → Conv T m .intToPointer src dst (.int v) m (.ptr p)
  /-- Pointer to pointer (C11 6.3.2.3p1, p2, p7): the value is unchanged.
  A result that is not correctly aligned for the referenced type is
  undefined (6.3.2.3p7), at the conversion itself, whatever is done with
  the result: the pointer must be aligned for it in every consistent
  placement (`Mem.Aligned`, as for an access; docs/C-SEMANTICS.md,
  *Alignment*). A conversion from `void *` is not checked: its value may
  be a pointer to the destination type converted to `void *`, which
  converts back to a pointer equal to it (6.3.2.3p1), aligned or not (an
  `int *` from the integer 1, 6.3.2.3p5); an access through the result
  is still checked. -/
  | ptrToPtr {src dst q p} : dst = .pointer q → (fromVoidPtr src = true ∨ m.Aligned (m.norm p) (ptrAlign T q)) →
      Conv T m .pointerToPointer src dst (.ptr p) m (.ptr p)
  /-- A cast to `void` discards the value (C11 6.3.2.2). -/
  | toVoid {src dst v} : Conv T m .toVoid src dst v m .void
  /-- An integer of at most 64 bits to a floating type (C11 6.3.1.4p2,
  `intToFlt`): always defined. (The result is named by an equation, so
  that `cases` on a conversion to a given value can unify it.) -/
  | intToFlt {k src dst k₁ fk f v r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      T.intWidth k₁ ≤ 64 → dst = .float fk → fltFmt T fk = some f → intToFlt T k₁ f v = r →
      Conv T m k src dst (.int v) m r
  /-- A floating value to an integer type of at most 64 bits other than
  `_Bool` (C11 6.3.1.4p1, `fltToInt`; the wider types are `fltToWide`,
  as for `intToFlt` and `wideToFlt`): undefined when the truncated value is out of
  range, and for a NaN or an infinity, so there is no rule for those.
  Conversion to `_Bool` is `toBool` (6.3.1.2). -/
  | fltToInt {k src dst fk f k₂ v r} : (k = .assign ∨ k = .cast) → src = .float fk → fltFmt T fk = some f →
      dst = .int k₂ → k₂ ≠ .bool → T.intWidth k₂ ≤ 64 → fltToInt T k₂ f v = some r →
      Conv T m k src dst v m (.int r)
  /-- Between the floating types (C11 6.3.1.5, `FltConv`): any result the
  C view permits; never undefined. -/
  | fltToFlt {k src dst fk₁ fk₂ f₁ f₂ v v'} :
      (k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) → src = .float fk₁ →
      fltFmt T fk₁ = some f₁ → dst = .float fk₂ → fltFmt T fk₂ = some f₂ → FltConv f₁ f₂ v v' →
      Conv T m k src dst v m v'
  -- The complex slice (C11 6.3.1.6, 6.3.1.7; docs/C-SEMANTICS.md,
  -- *Complex types*). A complex value never converts by the integer
  -- promotions or the default argument promotions (6.5.2.2p6 promotes
  -- only `float`).
  /-- An integer of at most 64 bits to a complex type (C11 6.3.1.7p1): the
  real part is the integer converted to the corresponding real type
  (`intToFlt`), the imaginary part `+0`. -/
  | intToCplx {k src dst k₁ fk f v re r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      T.intWidth k₁ ≤ 64 → dst = .complex fk → cplxFmt T fk = some f → intToFlt T k₁ f v = re →
      cplxOfParts re (f.val f.zero) = some r → Conv T m k src dst (.int v) m r
  /-- A real floating value to a complex type (C11 6.3.1.7p1): the real
  part converted to the corresponding real type (`FltConv`), the
  imaginary part `+0`. -/
  | fltToCplx {k src dst fk₁ fk₂ f₁ f₂ v re r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) →
      src = .float fk₁ → fltFmt T fk₁ = some f₁ → dst = .complex fk₂ → cplxFmt T fk₂ = some f₂ →
      FltConv f₁ f₂ v re → cplxOfParts re (f₂.val f₂.zero) = some r → Conv T m k src dst v m r
  /-- Between the complex types (C11 6.3.1.6): each part converted
  (`FltConv`). -/
  | cplxToCplx {k src dst fk₁ fk₂ f₁ f₂ v re im re' im' r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) →
      src = .complex fk₁ → cplxFmt T fk₁ = some f₁ → dst = .complex fk₂ → cplxFmt T fk₂ = some f₂ →
      cplxRe v = some re → cplxIm v = some im → FltConv f₁ f₂ re re' → FltConv f₁ f₂ im im' →
      cplxOfParts re' im' = some r → Conv T m k src dst v m r
  /-- A complex value to a real floating type (C11 6.3.1.7p2): the
  imaginary part is discarded and the real part converted (`FltConv`).
  The usual arithmetic conversions never convert a complex operand to a
  real type (6.3.1.8p1: the domain is kept). -/
  | cplxToFlt {k src dst fk₁ fk₂ f₁ f₂ v re r} : (k = .assign ∨ k = .cast) →
      src = .complex fk₁ → cplxFmt T fk₁ = some f₁ → dst = .float fk₂ → fltFmt T fk₂ = some f₂ →
      cplxRe v = some re → FltConv f₁ f₂ re r → Conv T m k src dst v m r
  /-- A complex value to an integer type of at most 64 bits other than
  `_Bool` (C11 6.3.1.7p2, 6.3.1.4p1): the imaginary part is discarded and
  the real part converted (`fltToInt`), undefined where that is. To
  `_Bool` the conversion is `toBool` (6.3.1.2: either part nonzero). -/
  | cplxToInt {k src dst fk f k₂ v re r} : (k = .assign ∨ k = .cast) → src = .complex fk →
      cplxFmt T fk = some f → dst = .int k₂ → k₂ ≠ .bool → T.intWidth k₂ ≤ 64 → cplxRe v = some re →
      fltToInt T k₂ f re = some r → Conv T m k src dst v m (.int r)
  /-- An integer of more than 64 bits (`__int128`, `unsigned __int128`)
  to a complex type (C11 6.3.1.7p1): the real part is the integer
  converted to the corresponding real type (`wideIntToFlt`, as
  `wideToFlt`), the imaginary part `+0`. -/
  | wideToCplx {k src dst k₁ fk f v re r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      64 < T.intWidth k₁ → dst = .complex fk → cplxFmt T fk = some f → wideIntToFlt f v = re →
      cplxOfParts re (f.val f.zero) = some r → Conv T m k src dst (.int v) m r
  /-- A complex value to an integer type of more than 64 bits (C11
  6.3.1.7p2, 6.3.1.4p1): the imaginary part is discarded and the real
  part converted (`fltToInt`, as `fltToWide`), undefined where that is. -/
  | cplxToWide {k src dst fk f k₂ v re r} : (k = .assign ∨ k = .cast) → src = .complex fk →
      cplxFmt T fk = some f → dst = .int k₂ → 64 < T.intWidth k₂ → cplxRe v = some re →
      fltToInt T k₂ f re = some r → Conv T m k src dst v m (.int r)
  -- Small constructs (docs/C-SEMANTICS.md, *Small constructs*): identity
  -- casts, and the integer types wider than 64 bits to and from the
  -- floating types.
  /-- A cast of a pointer to its own type (`(int *)p` for an `int *p`; the
  frontend's identity `cast`, `ConvKind.cast` with `fromCast`): the value
  is unchanged (C11 6.5.4p5; 6.3p2: a conversion to a compatible type does
  not change the value). The operand already has the type, so no
  alignment is asked. An indeterminate operand has no rule (undefined, as
  for `pointerToPointer`). The type is the operand's own, as the frontend
  writes it up to `typedef` names (`CType.same`, the frontend's own
  comparison: also a pointer to an atomic type, which `tyCompat`
  does not compare), or a compatible one. -/
  | castPtr {src dst q p} : src = .pointer q → (CType.same src dst = true ∨ tyCompat src dst = true) →
      Conv T m .cast src dst (.ptr p) m (.ptr p)
  /-- A cast of a structure or union to its own type (`(struct S)s`), which
  GCC accepts as an extension (6.5.4p2 makes it a constraint violation in
  ISO C): the value is unchanged. The missing value of a call that reached
  the `}` of a non-`void` function has no rule (undefined, 6.9.1p12). -/
  | castComp {src dst c v} : src = .composite c → dst = .composite c → v ≠ .void →
      Conv T m .cast src dst v m v
  /-- An integer of more than 64 bits (`__int128`, `unsigned __int128`) to a
  floating type (C11 6.3.1.4p2, `wideIntToFlt`): rounded to nearest, never
  undefined (F.3: a value that rounds beyond `float`'s range, from
  `2^128 - 2^103` up, becomes an infinity; one between the largest
  finite `float` and that bound rounds to it). -/
  | wideToFlt {k src dst k₁ fk f v r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      64 < T.intWidth k₁ → dst = .float fk → fltFmt T fk = some f → wideIntToFlt f v = r →
      Conv T m k src dst (.int v) m r
  /-- A floating value to an integer type of more than 64 bits (C11
  6.3.1.4p1, `fltToInt`, whose range is the type's): undefined when the
  truncated value is out of range, and for a NaN or an infinity. -/
  | fltToWide {k src dst fk f k₂ v r} : (k = .assign ∨ k = .cast) → src = .float fk → fltFmt T fk = some f →
      dst = .int k₂ → 64 < T.intWidth k₂ → fltToInt T k₂ f v = some r →
      Conv T m k src dst v m (.int r)

/-- A floating type with values on the target. -/
def IsFlt (T : Target) : CType → Prop
  | .float k => (fltFmt T k).isSome
  | _ => False

/-- A complex type with values on the target. -/
def IsCplx (T : Target) : CType → Prop
  | .complex k => (cplxFmt T k).isSome
  | _ => False

/-- An integer type of at most 64 bits (not `__int128`), the integer
types the floating conversions cover. -/
def IsInt64 (T : Target) : CType → Prop
  | .int k => T.intWidth k ≤ 64
  | _ => False

/-- An integer type of more than 64 bits (`__int128`, `unsigned __int128`). -/
def IsWideInt (T : Target) : CType → Prop
  | .int k => 64 < T.intWidth k
  | _ => False

/-- The conversions to, from and between the complex types that the
slice covers (`Conv.intToCplx`, `fltToCplx`, `cplxToCplx`, `cplxToFlt`,
`cplxToInt`, `wideToCplx`, `cplxToWide`). -/
def CplxConvInSlice (T : Target) (k : ConvKind) (src dst : CType) : Prop :=
  ((k = .usualArith ∨ k = .assign ∨ k = .cast) ∧ (IsInt64 T src ∨ IsWideInt T src ∨ IsFlt T src ∨ IsCplx T src) ∧
    IsCplx T dst) ∨
  ((k = .assign ∨ k = .cast) ∧ IsCplx T src ∧ (IsFlt T dst ∨ (IsInt64 T dst ∧ dst ≠ .int .bool) ∨ IsWideInt T dst))

/-- A cast to the operand's own type that is no arithmetic conversion: of
a pointer (`Conv.castPtr`), or of a structure or union (`Conv.castComp`). -/
def CastSame (src dst : CType) : Prop :=
  (∃ q, src = .pointer q ∧ (CType.same src dst = true ∨ tyCompat src dst = true)) ∨
    ∃ c, src = .composite c ∧ dst = .composite c

/-- The conversions the slice covers: every conversion in this domain
either has a result (`Conv`) or is undefined. -/
def ConvInSlice (T : Target) (k : ConvKind) (src dst : CType) : Prop :=
  match k with
  | .intPromotion | .usualArith | .defaultArgPromotion | .assign | .cast =>
      ((∃ k₁, src = .int k₁) ∧ ∃ k₂, dst = .int k₂) ∨
      ((k = .usualArith ∨ k = .assign ∨ k = .cast) ∧ IsInt64 T src ∧ IsFlt T dst) ∨
      ((k = .assign ∨ k = .cast) ∧ IsFlt T src ∧ IsInt64 T dst ∧ dst ≠ .int .bool) ∨
      ((k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) ∧ IsFlt T src ∧ IsFlt T dst) ∨
      ((k = .usualArith ∨ k = .assign ∨ k = .cast) ∧ IsWideInt T src ∧ IsFlt T dst) ∨
      ((k = .assign ∨ k = .cast) ∧ IsFlt T src ∧ IsWideInt T dst) ∨
      (k = .cast ∧ CastSame src dst) ∨
      CplxConvInSlice T k src dst
  -- C23 6.3.1.2, 6.3.2.4: `nullptr_t` converts to `_Bool` (false) and a
  -- null pointer constant to `nullptr_t` (`nullptr`); a missing value
  -- (`.void`) has no conversion, so using it is undefined (6.9.1p12).
  | .toBool => IsScalar T src ∨ src = .nullptr
  | .nullToPointer => (∃ q, dst = .pointer q) ∨ dst = .nullptr
  | .pointerToInt => (∃ q, src = .pointer q) ∧ ∃ k, dst = .int k
  | .intToPointer => (∃ k, src = .int k) ∧ ∃ q, dst = .pointer q
  | .pointerToPointer => (∃ q, src = .pointer q) ∧ ∃ q, dst = .pointer q
  | .toVoid => True
  | _ => False

/-! ### ABI-level values -/

/-- A value crossing the boundary with the environment, at the ABI level:
the `w` bits of an integer or pointer argument or result (an `int` is 32
bits, a pointer 64 bits as its address), or the `w` bits of a value of
class SSE (psABI §3.2.3). -/
inductive AbiVal where
  | mk (w : Nat) (v : BitVec w)
  /-- **The floats slice, the ABI (PR 2).** A value of class SSE: the
  bit pattern of a `float` (`w = 32`) or a `double` (`w = 64`), passed in
  the low `w` bits of an `%xmm` register (psABI §3.2.3). The event
  records the class, so an `int` and a `float` of one width, which
  travel in different registers, are different values (a call through
  a mismatched declaration cannot match a trace of the other class).
  `ToAbi` and `OfAbi` convert a `float` or `double` to and from one; the
  target reads them (`Target.Open.argVals`, `Target.Open.retVal`). -/
  | sse (w : Nat) (v : BitVec w)
  deriving DecidableEq, Repr

/-- The width in bits of the ABI value of an integer or pointer type
(class INTEGER, `AbiVal.mk`). -/
def abiWidth (T : Target) (t : CType) : Option Nat :=
  match t with
  | .int _ | .pointer _ => (scalarSize T t).map (8 * ·)
  -- Floating values cross the boundary in SSE registers (`AbiVal.sse`,
  -- `fltFmt`): none.
  | _ => none

/-- A unit value of type `t` as an ABI value. A pointer becomes its
address, exposing its block (TS 6010: the environment may convert it).
A `float` or `double` becomes its bit pattern, of class SSE (psABI
§3.2.3), unchanged (a NaN keeps its sign and payload; the conversion to
the parameter type, if any, is the caller's, C11 6.5.2.2p7). A `long
double` has none (`noAbiTy`). An indeterminate value has none: passing
one to the environment is undefined (docs/C-SEMANTICS.md,
*Restrictions*). -/
inductive ToAbi (T : Target) (m : Mem) : CType → Val → Mem → AbiVal → Prop
  | int {k v n} : scalarSize T (.int k) = some n → ToAbi T m (.int k) (.int v) m (.mk (8 * n) (BitVec.ofInt (8 * n) v))
  | ptr {q p m' a} : m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a → ToAbi T m (.pointer q) (.ptr p) m' (.mk 64 a)
  -- The floats slice, the C side of the ABI: SSE values.
  | f32 {k b} : abiFmt T k = some .f32 → ToAbi T m (.float k) (.f32 b) m (.sse 32 b)
  | f64 {k b} : abiFmt T k = some .f64 → ToAbi T m (.float k) (.f64 b) m (.sse 64 b)

/-- The value of a volatile access's event (`Event.vol`) as an ABI value:
an integer as `ToAbi` has it; a floating value as its bit pattern; a pointer as its address, revealed but not
exposed (`Mem.RevealPtr`). The event puts the address in the trace, but
the access converts no pointer to an integer, and only such a
conversion exposes (TS 6010, PNVI-ae-udi): a pointer stored to or loaded
from a volatile object does not let the environment use its object
(docs/C-SEMANTICS.md, *Volatile accesses*). An indeterminate value, or a
pointer to a dead object, has none (an explicit restriction, as for
`ToAbi`). -/
inductive VolAbi (T : Target) (m : Mem) : CType → Val → Mem → AbiVal → Prop
  | int {k v n} : scalarSize T (.int k) = some n → VolAbi T m (.int k) (.int v) m (.mk (8 * n) (BitVec.ofInt (8 * n) v))
  | ptr {q p m' a} : m.LivePtr (m.norm p) → m.RevealPtr (m.norm p) m' → m'.ptrAddr (m.norm p) = some a →
      VolAbi T m (.pointer q) (.ptr p) m' (.mk 64 (BitVec.ofNat 64 a))
  /-- A floating value as its bit pattern (the access's full width; the
  call ABI of floating values is not involved). -/
  | f32 {k b} : fltFmt T k = some .f32 → VolAbi T m (.float k) (.f32 b) m (.mk 32 b)
  | f64 {k b} : fltFmt T k = some .f64 → VolAbi T m (.float k) (.f64 b) m (.mk 64 b)

/-- Convert a list of values (with their types). -/
inductive ToAbiList (T : Target) : Mem → List (CType × Val) → Mem → List AbiVal → Prop
  | nil {m} : ToAbiList T m [] m []
  | cons {m m₁ m' t v vs a as} : ToAbi T m t v m₁ a → ToAbiList T m₁ vs m' as →
      ToAbiList T m ((t, v) :: vs) m' (a :: as)

/-- An ABI value from the environment as a unit value of type `t`. The
width must be the type's; an integer is read with the type's signedness;
a `_Bool` must be 0 or 1 (otherwise the environment broke the ABI); a
pointer to an object type gets its provenance as by an integer-to-pointer
conversion: the environment passes addresses, and only exposed objects
are found (`Mem.IntToPtr`); a pointer to a function type designates the
function exposed at that address (`Mem.IntToFunPtr`), so a function
pointer passed to the environment and given back is the same pointer.
A bit-field width type (`IntKind.bits`) is no parameter or result type,
so none is read from the ABI. A `float` or `double` is read from an SSE
value of its width, any bit pattern, unchanged, a signalling NaN
included (the dialect's choice, docs/PROFILE.md, *NaN results*: Annex F
leaves signalling NaNs undefined, F.2.1); an INTEGER value is none, nor is an SSE one an
integer or a pointer. -/
inductive OfAbi (T : Target) (m : Mem) : CType → AbiVal → Mem → Val → Prop
  | int {k n} {v : BitVec (8 * n)} : k ≠ .bool → k.isBits = false → scalarSize T (.int k) = some n →
      OfAbi T m (.int k) (.mk (8 * n) v) m (.int (if T.isSigned k then v.toInt else v.toNat))
  | bool {v : BitVec 8} : v.toNat ≤ 1 → OfAbi T m (.int .bool) (.mk 8 v) m (.int v.toNat)
  | ptr {q a p} : (∀ f, q.ty ≠ .function f) → m.IntToPtr a p → OfAbi T m (.pointer q) (.mk 64 a) m.bumpAmb (.ptr p)
  | funPtr {q f a p} : q.ty = .function f → m.IntToFunPtr a p → OfAbi T m (.pointer q) (.mk 64 a) m (.ptr p)
  -- The floats slice, the C side of the ABI: SSE values.
  | f32 {k} {b : BitVec 32} : abiFmt T k = some .f32 → OfAbi T m (.float k) (.sse 32 b) m (.f32 b)
  | f64 {k} {b : BitVec 64} : abiFmt T k = some .f64 → OfAbi T m (.float k) (.sse 64 b) m (.f64 b)

inductive OfAbiList (T : Target) : Mem → List CType → List AbiVal → Mem → List Val → Prop
  | nil {m} : OfAbiList T m [] [] m []
  | cons {m m₁ m' t ts a as v vs} : OfAbi T m t a m₁ v → OfAbiList T m₁ ts as m' vs →
      OfAbiList T m (t :: ts) (a :: as) m' (v :: vs)

/-! ### Arguments of calls (C11 6.5.2.2p6) -/

/-- The unsigned type corresponding to a promoted signed one. -/
def corrUnsigned : IntKind → Option IntKind
  | .int => some .uint
  | .long => some .ulong
  | .llong => some .ullong
  | _ => none

/-- A pointer to a (qualified or unqualified) character type or `void`. -/
def charOrVoidPtr : CType → Bool
  | .pointer (.mk .void _ _) | .pointer (.mk (.int .char) _ _) | .pointer (.mk (.int .schar) _ _)
  | .pointer (.mk (.int .uchar) _ _) => true
  | _ => false

/-- The exceptions of C11 6.5.2.2p6 for a call without a prototype to a
K&R definition: a promoted signed integer type and the corresponding
unsigned one, the value representable in both; or two pointers to
character types or `void`. -/
def ArgExc (T : Target) (a p : CType) (v : Val) : Prop :=
  (∃ k k' x, ((a = .int k ∧ p = .int k') ∨ (a = .int k' ∧ p = .int k)) ∧ corrUnsigned k = some k' ∧
    v = .int x ∧ InRange T k x ∧ InRange T k' x) ∨
  (charOrVoidPtr a = true ∧ charOrVoidPtr p = true)

/-- The arguments of a call, of types `as` (as the call converted or
promoted them) and values `vs`, against the parameter types `ps` of the
function called (C11 6.5.2.2p6): as many of them, each of a compatible
type (`compat`, the caller's unit's type against the callee's,
`Linked.CompatTy`), or (`exc`, a call without a prototype to a K&R definition) one of
the exceptions `ArgExc`. With `variadic`, arguments beyond the
parameters are allowed. -/
inductive ArgsOK (T : Target) (compat : CType → CType → Prop) (exc variadic : Bool) :
    List CType → List CType → List Val → Prop
  | nil : ArgsOK T compat exc variadic [] [] []
  | extra {as vs} : variadic = true → ArgsOK T compat exc variadic as [] vs
  | cons {a as p ps v vs} : (compat a p ∨ (exc = true ∧ ArgExc T a p v)) →
      ArgsOK T compat exc variadic as ps vs → ArgsOK T compat exc variadic (a :: as) (p :: ps) (v :: vs)

end VerifiedCC.C
