/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Value

/-!
# Bit-fields

The memory operations of bit-field members (C17 6.7.2.1p10–p12;
docs/C-SEMANTICS.md, *Bit-fields*). The layout is the frontend's: each
bit-field member of a composite table entry carries a `BitFieldLayout`
(lean-c-frontend `docs/AST.md`, *The composite table*), computed under the
System V x86-64 rules as GCC applies them: the storage unit
(`unitOffset`, `unitSize`, bytes within the composite), the position of
the field's least significant bit in the unit read as a little-endian
integer (`bitPos`), the width and the signedness. The semantics never
recomputes a layout.

* **Reads** (`Mem.BFRead`) take the field's bits from the bytes that hold
  them (`bfCoverOff`, `bfCoverLen`), read as integers (a pointer fragment read
  as an integer exposes its block, as for any integer read). The value is
  the bits read as a `width`-bit unsigned or two's-complement integer
  (6.7.2.1p10: a bit-field is interpreted as an integer type of the
  specified width). If a byte holding a bit of the field is indeterminate,
  the value is indeterminate (`undef`), and using it is undefined as for
  any indeterminate value.
* **Writes** (`Mem.BFWrite`) are a read-modify-write of those bytes: the
  bits of the field become the value's low `width` bits (6.3.1.3: the
  conversion to the field's type; GCC reduces modulo `2 ^ width` for a
  signed field too, `bfWrap`), and the other bits keep their values. The
  other bits of an indeterminate byte take some value (`fill`): bytes are
  the semantics' unit of indeterminacy, so the byte, which now holds a
  determinate field, cannot stay indeterminate; any value for the rest of
  it is allowed, which is what a read-modify-write of the unit leaves
  there. This is a model choice (docs/C-SEMANTICS.md, *Bit-fields*).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- The offset, within the composite, of the first byte that holds a bit
of the field. -/
def bfCoverOff (bf : BitFieldLayout) : Nat := bf.unitOffset + bf.bitPos / 8

/-- The number of bytes that hold the field's bits, from `bfCoverOff`. -/
def bfCoverLen (bf : BitFieldLayout) : Nat := (bf.bitPos % 8 + bf.width + 7) / 8

/-- The position of the field's least significant bit within its first
byte. -/
def bfShift (bf : BitFieldLayout) : Nat := bf.bitPos % 8

/-- The value the field's bits hold, from the `bfCoverLen` bytes at
`bfCoverOff`, read as integers: a `width`-bit two's-complement integer for
a signed field, an unsigned one otherwise (C17 6.7.2.1p10, 6.2.6.2). -/
def bfValue (bf : BitFieldLayout) (ints : List (BitVec 8)) : Int :=
  let raw := natOfBytes ints / 2 ^ (bfShift bf) % 2 ^ bf.width
  if bf.signed then (BitVec.ofNat bf.width raw).toInt else raw

/-- The value of a field whose bytes are `bs` as integers, or
indeterminate if one of them is (`none`). -/
def bfVal (bf : BitFieldLayout) : Option (List (BitVec 8)) → Val
  | some ints => .int (bfValue bf ints)
  | none => .undef

/-- The value a field holds after `x` is stored to it: `x` reduced modulo
`2 ^ width` into the field's range, its unsigned one (C17 6.3.1.3p2) or
signed one (6.3.1.3p3: implementation-defined; GCC reduces modulo
`2 ^ width`, docs/PROFILE.md, *Integers*). -/
def bfWrap (bf : BitFieldLayout) (x : Int) : Int :=
  if bf.signed then wrapS bf.width x else wrapU bf.width x

/-- The right operand of an assignment (or an initialiser) is the implicit
conversion of a real floating value, or of a complex one (whose real part
is converted, C17 6.3.1.7p2), to the field's declared type. The
conversion is then to the field itself, a type of `width` bits (C17
6.7.2.1p10), so it is undefined unless the value's integral part fits
the field (6.3.1.4p1): the reduction modulo `2 ^ width` applies to
integer sources only (`Red.bfAssign`, `Step.initBFV`). An explicit cast
converts to its own type first, as written. -/
def bfFromFloat : Ast.Expr → Bool
  | .mk (.conv .assign e _ _ _) _ _ _ => match e.ty.ty with
    | .float _ => true
    | .complex _ => true
    | _ => false
  | _ => false

/-- The bytes `olds`, with the field's bits replaced by the low `width`
bits of `x` and every other bit as it was. -/
def bfMerge (bf : BitFieldLayout) (olds : List (BitVec 8)) (x : Int) : List (BitVec 8) :=
  let u := natOfBytes olds
  let mask := (2 ^ bf.width - 1) * 2 ^ (bfShift bf)
  let bits := (BitVec.ofInt bf.width x).toNat * 2 ^ (bfShift bf)
  bytesOfInt olds.length ((u - (u &&& mask) + bits : Nat) : Int)

/-- The bytes of `bs` as integers, an indeterminate one (`none`) replaced
by the byte of `fill` at its position. -/
def fillIndet : List (Option (BitVec 8)) → List (BitVec 8) → List (BitVec 8)
  | o :: os, f :: fs => o.getD f :: fillIndet os fs
  | _, _ => []

/-- An indeterminate value (`undef`, or the partly indeterminate `mixed`),
which may be copied (docs/C-SEMANTICS.md, *Bytes and the
uninitialised-read rule*): stored into a bit-field without a conversion
(`Red.bfAssignIndet`, `Step.initBFIndet`). -/
def bfIndetVal : Val → Bool
  | .undef | .mixed _ => true
  | _ => false

/-- The mask of the field's bits in byte `i` of the bytes that hold them. -/
def bfByteMask (bf : BitFieldLayout) (i : Nat) : Nat := (2 ^ bf.width - 1) * 2 ^ (bfShift bf) / 2 ^ (8 * i) % 256

/-- The bytes of `bs` (the bytes that hold the field, from byte `i`) of
which a store keeps some bits: all but those the field fills. A store
reads only these, so only their pointer fragments are exposed
(`BFWrite`). This is a model choice about exposure, not GCC's access
width: GCC may load a byte the field fills (for `unsigned a:12` it loads
and stores both bytes; docs/C-SEMANTICS.md, *Bit-fields*). -/
def bfKept (bf : BitFieldLayout) : Nat → List AByte → List AByte
  | _, [] => []
  | i, b :: bs => (if bfByteMask bf i = 255 then [] else [b]) ++ bfKept bf (i + 1) bs

namespace Mem

/-- The bytes of block `blk` that hold the bits of the field `bf` of the
composite at offset `o`. -/
def bfBytes (blk : Block) (bf : BitFieldLayout) (o : Nat) : List AByte :=
  getBytes blk (o + bfCoverOff bf) (bfCoverLen bf)

/-- Read the bit-field `bf` of the composite at offset `o` of block `b`
(C17 6.3.2.1p2, 6.7.2.1p10): its bytes read as integers, exposing the
blocks of pointer fragments among them (TS 6010, as `Decode.int`); the
value is indeterminate if one of them is. -/
inductive BFRead (m : Mem) (bf : BitFieldLayout) (b : BlockId) (o : Nat) : Mem → Val → Prop
  | mk {blk m'} : m.blocks b = some blk → ExposeFrags m (bfBytes blk bf o) m' →
      BFRead m bf b o m' (bfVal bf (m'.intBytes (bfBytes blk bf o)))

/-- Write `x` to the bit-field `bf` of the composite at offset `o` of
block `b` (C17 6.5.16.1p2, 6.7.2.1p10): a read-modify-write of the bytes
that hold its bits (`bfMerge`), which are read as integers first,
the pointer fragments of those it keeps bits of exposed (as `BFRead`;
`bfKept`: a byte the field fills is overwritten without being read, so
its fragment is not exposed); the other bits of an
indeterminate byte take any value (`fill`). Whether the object may be
written is the caller's to check. -/
inductive BFWrite (m : Mem) (bf : BitFieldLayout) (b : BlockId) (o : Nat) (x : Int) : Mem → Prop
  | mk {blk m₁ blk₁ fill} : m.blocks b = some blk → ExposeFrags m (bfKept bf 0 (bfBytes blk bf o)) m₁ →
      m₁.blocks b = some blk₁ → fill.length = bfCoverLen bf →
      BFWrite m bf b o x (m₁.update b (setBytes blk₁ (o + bfCoverOff bf)
        ((bfMerge bf (fillIndet ((bfBytes blk₁ bf o).map m₁.intByte) fill) x).map .int)))

end Mem

/-- The bits the field `bf` of the structure or union at offset `o`
occupies in each byte `j` of a block (`bfByteMask`, from the first byte
that holds them, `bfCoverOff`); none in a byte before that one. -/
def bfMask (bf : BitFieldLayout) (o : Nat) : Nat → BitVec 8 :=
  fun j => if j < o + bfCoverOff bf then 0 else BitVec.ofNat 8 (bfByteMask bf (j - (o + bfCoverOff bf)))

/-- The field `bf` of the structure or union at offset `o` of the block
may be modified (C17 6.7.3p6): the bits it occupies, of the bytes that
hold them, are writable (`Block.WritableAt`, with the field's mask of
each byte, `bfMask`), so a `const` bit-field sharing a byte with it
does not make the store undefined. -/
def Block.BFWritable (blk : Block) (bf : BitFieldLayout) (o : Nat) : Prop :=
  blk.WritableAt (o + bfCoverOff bf) (bfCoverLen bf) (bfMask bf o)

/-- The storage unit of the bit-field `bf` of the structure or union at
offset `off` of block `b` lies within a live object (the initialisation
of an automatic object's bit-field, `Step.initBFV`, or of a compound
literal's, `Red.litStoreBF`). -/
def BFInit (m : Mem) (b : BlockId) (off : Nat) (bf : BitFieldLayout) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ blk.isObject ∧ off + bf.unitOffset + bf.unitSize ≤ blk.size

end VerifiedCC.C
