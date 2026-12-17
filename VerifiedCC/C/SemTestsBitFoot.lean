/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsBitfields

/-!
# Regression tests of the C semantics: bit-level footprints

Unsequenced accesses that involve a bit-field are compared by bit
(docs/C-SEMANTICS.md, *Bit-fields*, *Unsequenced accesses*;
`Touch.BitSame`, `Touch.BitsMeet`). A bit-field is a scalar object of
its own (C17 6.5p2 speaks of "the same scalar object"; the memory
location of 3.14 concerns data races between threads; distinct declared
members are distinct objects, whatever their storage), so:

* a character view of a byte (through a pointer, `Touch.repr`) conflicts
  with a bit-field access when the byte holds any bit of the field and
  one of the two is a write: a character read
  or store (`bit_char_read_conflict`, `bit_char_store_conflict`), the
  ordinary store `*(unsigned char *)&s = s.a++` (`bf_byte_store_clash_ub`;
  settled by a comma it is defined, `bf_byte_store_comma_ok`), a
  character load with a pending field store in its designator
  (`load_byte_bf_clash_ub`), a whole read of the structure
  (`agg_read_bf_conflict`), and a compound literal's field
  initialisation (`lit_bf_shared_byte_conflict`); a byte access through a
  declared member is to that member, so an overlapping member of a union
  does not (`union_member_bf_defined`, `union_member_store_defined`);
* a byte access to a byte that holds no bit of the field does not
  (`bf_byte_other_defined`, `bf_bits_meet` at the byte boundaries);
* two distinct bit-fields never conflict: two fields of one byte, of one
  memory location in different storage units, separated by a zero-width
  bit-field (`bf_distinct_fields_defined`), or overlapping in a union
  (`bf_union_overlap_defined`).

The layouts are the frontend's (`frontend_layouts`), with `struct S1` of
`SemTestsBitfields` for the rest.
-/

namespace VerifiedCC.C.SemTestsBitFoot

open Lean Elab Tactic
open CFrontend CFrontend.Ast
open VerifiedCC.C.SemTests (T intTy)
open VerifiedCC.C.SemTestsBitfields (bfA bfB bfC bfD bfF uintTy s1Ty X memB gccS1 charW charR parse
  compNamed expectEq sE ex fE bfL)

/-! ### The layouts -/

/-- `struct S2 { unsigned a:30; unsigned b:4; }`: `b` in the next
`unsigned` unit, but one memory location with `a` (3.14). -/
def s2A : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 30, «signed» := false }
def s2B : BitFieldLayout := { unitOffset := 4, unitSize := 4, bitPos := 0, width := 4, «signed» := false }

/-- `struct S6 { unsigned a:3; unsigned :0; unsigned b:3; }`: `b` after
the zero-width bit-field, in the next unit. -/
def s6A : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := false }
def s6B : BitFieldLayout := { unitOffset := 4, unitSize := 4, bitPos := 0, width := 3, «signed» := false }

/-- `union U2 { unsigned a:3; unsigned b:5; unsigned i; unsigned char c; }`:
`a` and `b` overlap in the low bits of byte 0. -/
def u2A : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := false }
def u2B : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 5, «signed» := false }

def layoutSrc : String :=
  "struct S2 { unsigned a:30; unsigned b:4; };
struct S6 { unsigned a:3; unsigned :0; unsigned b:3; };
union U2 { unsigned a:3; unsigned b:5; unsigned i; unsigned char c; };
struct S2 g2; struct S6 g6; union U2 g7;"

/-- The member `i`'s bit-field layout in `c`. -/
def bfOf (c : Composite) (i : Nat) : Option BitFieldLayout := c.members[i]?.bind (·.bitField)

/-- **The frontend's layouts are the ones these tests use** (GCC's System
V placement): `S2.b` in the second `unsigned` unit, `S6.b` after the
zero-width bit-field at offset 4, `U2.a` and `U2.b` from bit 0 of the
union. -/
theorem frontend_layouts : True := by
  run_tac do
    let p ← match parse layoutSrc with
      | .ok p => pure p
      | .error ids => throwError m!"rejected: {ids}"
    let s2 ← compNamed p "S2"
    let s6 ← compNamed p "S6"
    let u2 ← compNamed p "U2"
    expectEq "S2.a" (bfOf s2 0) (some s2A)
    expectEq "S2.b" (bfOf s2 1) (some s2B)
    expectEq "S6.a" (bfOf s6 0) (some s6A)
    expectEq "S6.b" (bfOf s6 2) (some s6B)
    expectEq "U2.a" (bfOf u2 0) (some u2A)
    expectEq "U2.b" (bfOf u2 1) (some u2B)
    expectEq "U2 size" u2.size 4
  trivial

instance (x y : Touch) : Decidable (x.Same y) := by unfold Touch.Same; infer_instance
instance (f g : Footprint) : Decidable (Conflict f g) := by unfold Conflict; infer_instance
instance (fp : Footprint) (t : Touch) : Decidable (WriteClash fp t) := by unfold WriteClash; infer_instance

/-! ### Bytes against bits -/

/-- **`(s.a = 1) + *(unsigned char *)&s` is undefined**: the character
read of byte 0 reads the representation of `a`, whose bits are in it,
unsequenced with the store (C17 6.5p2). So is a character read of byte
1 against a store to `d`, which straddles bytes 1 to 6, and of byte 6. -/
theorem bit_char_read_conflict :
    Conflict (bfFoot bfA true 0 0) [charR 0] ∧ Conflict [charR 0] (bfFoot bfA true 0 0) ∧
      Conflict (bfFoot bfD true 0 0) [charR 1] ∧ Conflict (bfFoot bfD true 0 0) [charR 6] := by
  decide

/-- **A character store to a byte holding a bit of the field conflicts
with a read or a store of it** (`(s.a = 1) + (*(unsigned char *)&s =
2)`, `s.a + (*(unsigned char *)&s = 2)`); two reads do not (`s.a +
*(unsigned char *)&s`). -/
theorem bit_char_store_conflict :
    Conflict (bfFoot bfA true 0 0) [charW 0] ∧ Conflict (bfFoot bfA false 0 0) [charW 0] ∧
      Conflict (bfFoot bfD false 0 0) [charW 3] ∧ ¬ Conflict (bfFoot bfA false 0 0) [charR 0] := by
  decide

/-- **The boundaries** (`Touch.BitsMeet`: bit `j` is in byte `j / 8`):
`b`, bits 3 to 7, is in byte 0 and not byte 1; `c`, bit 8, in byte 1
and not byte 0; `d`, bits 9 to 48, in bytes 1 to 6 and not byte 7; `f`,
the low bits of byte 9, not in byte 8 (the character member `e`) or 10.
A byte of another object, or of the same one at another offset in its
block, meets none. -/
theorem bf_bits_meet :
    Conflict (bfFoot bfB true 0 0) [charR 0] ∧ ¬ Conflict (bfFoot bfB true 0 0) [charW 1] ∧
      Conflict (bfFoot bfC true 0 0) [charR 1] ∧ ¬ Conflict (bfFoot bfC true 0 0) [charW 0] ∧
      ¬ Conflict (bfFoot bfD true 0 0) [charW 7] ∧ ¬ Conflict (bfFoot bfD true 0 0) [charW 0] ∧
      Conflict (bfFoot bfF true 0 0) [charW 9] ∧ ¬ Conflict (bfFoot bfF true 0 0) [charW 8] ∧
      ¬ Conflict (bfFoot bfF true 0 0) [charW 10] ∧
      ¬ Conflict (bfFoot bfA true 0 0) [⟨true, 1, 0, 1, false, false, true⟩] ∧
      ¬ Conflict (bfFoot bfA true 0 16) [charW 0] ∧ Conflict (bfFoot bfA true 0 16) [charW 16] := by
  decide

/-- **`(s.a = 1) + ((unsigned char *)&s)[1]` and `(s.a = 1) +
(((unsigned char *)&s)[1] = 2)` are defined**: byte 1 holds no bit of
`a`. Only a one-byte view meets a bit-field, as only a byte access
meets another scalar (`Touch.Same`): a wider access over bytes 0 to 3 is
an access of its own type, not a character view (6.5p7 is not checked:
the compiler does no type-based alias analysis). -/
theorem bf_byte_other_defined :
    ¬ Conflict (bfFoot bfA true 0 0) [charR 1] ∧ ¬ Conflict (bfFoot bfA true 0 0) [charW 1] ∧
      ¬ Conflict (bfFoot bfA true 0 0) [⟨false, 0, 0, 4, false, false, true⟩] ∧
      ¬ Conflict (bfFoot bfF true 0 0) [charR 8] := by
  decide

/-! ### Two bit-fields -/

/-- **Distinct bit-fields do not conflict, whatever memory location they
are in** (C17 6.5p2: the same scalar object): `a` and `b` of one byte
(`(s.a = 1) + (s.b = 2)`, `s.a + (s.b = 1)`); `S2.a` and `S2.b`, one
memory location (3.14) in two storage units; `S6.a` and `S6.b`,
separated by a zero-width bit-field; `d` and `f`, separated by an
ordinary member. -/
theorem bf_distinct_fields_defined :
    ¬ Conflict (bfFoot bfA true 0 0) (bfFoot bfB true 0 0) ∧
      ¬ Conflict (bfFoot bfA false 0 0) (bfFoot bfB true 0 0) ∧
      ¬ Conflict (bfFoot s2A true 0 0) (bfFoot s2B true 0 0) ∧
      ¬ Conflict (bfFoot s6A true 0 0) (bfFoot s6B true 0 0) ∧
      ¬ Conflict (bfFoot bfD true 0 0) (bfFoot bfF true 0 0) ∧
      Conflict (bfFoot s2B true 0 0) (bfFoot s2B false 0 0) := by
  decide

/-- **Overlapping bit-fields of a union do not conflict**: `(u.a = 1) +
(u.b = 2)` and `(u.a = 1) + u.b` with `unsigned a:3; unsigned b:5`, both
from bit 0, are defined (C17 6.5p2: distinct declared members are
distinct scalar objects, whatever their storage). Each field conflicts
with itself. -/
theorem bf_union_overlap_defined :
    ¬ Conflict (bfFoot u2A true 0 0) (bfFoot u2B false 0 0) ∧
      ¬ Conflict (bfFoot u2B true 0 0) (bfFoot u2A false 0 0) ∧
      ¬ Conflict (bfFoot u2A true 0 0) (bfFoot u2B true 0 0) ∧
      Conflict (bfFoot u2B true 0 0) (bfFoot u2B false 0 0) := by
  decide

/-- **A member of a union overlapping a bit-field does not conflict with
it**, in either direction, whatever the member: `((u.i = 2) != 0) + u.a`
and `(u.a = 1) + u.i` (the wider `i`), `(u.a = 1) + u.c` and `(u.c = 1) +
u.a` (the character member `c`): member accesses (`repr` false), to
distinct objects (C17 6.5p2, 6.2.5p20). **A character view of the
union's byte does** (`(u.a = 1) + *(unsigned char *)&u`). -/
theorem union_member_bf_defined :
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false⟩] (bfFoot u2A false 0 0) ∧
      ¬ Conflict (bfFoot u2A true 0 0) [⟨false, 0, 0, 4, false, false, false⟩] ∧
      ¬ Conflict (bfFoot u2A true 0 0) [⟨false, 0, 0, 1, false, false, false⟩] ∧
      ¬ Conflict [⟨true, 0, 0, 1, false, false, false⟩] (bfFoot u2A false 0 0) ∧
      Conflict (bfFoot u2A true 0 0) [charR 0] ∧ Conflict [charW 0] (bfFoot u2B false 0 0) := by
  decide

/-- **A whole read of the structure conflicts with an unsequenced store
to a bit-field of it** (`g(s, s.b = 1)`: `Red.loadAgg`'s byte reads,
`aggTouches`, meet `b`'s bits), and a whole store with a read of one;
two reads do not. -/
theorem agg_read_bf_conflict :
    Conflict (aggTouches false 0 0 16) (bfFoot bfB true 0 0) ∧
      Conflict (aggTouches true 0 0 16) (bfFoot bfF false 0 0) ∧
      ¬ Conflict (aggTouches false 0 0 16) (bfFoot bfB false 0 0) ∧
      ¬ Conflict (aggTouches false 0 16 16) (bfFoot bfB true 0 0) := by
  decide

/-- **A compound literal's field initialisation conflicts with an
unsequenced character read of a byte it shares with another field**
(`bfInitFoot`, through a pointer to an earlier instance of the
literal): `a` holds only bits 0 to 2 of byte 0. -/
theorem lit_bf_shared_byte_conflict :
    Conflict (bfInitFoot bfA 0 0) [charR 0] ∧ ¬ Conflict (bfInitFoot bfA 0 0) [charR 1] := by
  decide

/-! ### The ordinary store against a pending bit-field write -/

def ucharTy : QualType := .mk (.int .uchar) {} none

/-- `*(unsigned char *)&s`: a character lvalue that may be the
representation of another object (`lvRepr`). -/
def sByteE : Ast.Expr :=
  let pc : QualType := .mk (.pointer ucharTy) {} none
  .mk (.deref (.mk (.conv .pointerToPointer
      (.mk (.addrOf sE) (.mk (.pointer s1Ty) {} none) .rvalue default) true false) pc .rvalue default) true)
    ucharTy .lvalue default

theorem sByteE_repr : lvRepr sByteE = true := by decide

/-- The right operand `s.a++` (or `(s.a++, 7)`, settled), of type
`unsigned char` after its conversion. -/
def rhsE : Ast.Expr := .mk (.intConst 7) ucharTy .rvalue default

/-- The footprint of `s.a++`: the read and the pending write of `a`. -/
def incA : Footprint := bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0

theorem noConflict_nil_left (g : Footprint) : NoConflict [[], g] := by
  intro i j f g' hij hf hg ⟨x, hx, y, hy, _⟩
  match i, j with
  | 0, _ => cases hf; simp at hx
  | 1, 0 => cases hg; simp at hy
  | 1, 1 => exact hij rfl
  | _ + 2, _ => simp at hf
  | 1, _ + 2 => simp at hg

/-- **`*(unsigned char *)&s = s.a++` is undefined** (C17 6.5p2, 6.5.16p3:
the store to byte 0 is sequenced after the right operand's value
computation only, not after the increment's store to `a`, whose bits are
in byte 0): `Red.assign`'s `WriteClash` meets the pending write by bit
(`Touch.BitsMeet`), so there is no step. -/
theorem bf_byte_store_clash_ub (r' : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign sByteE rhsE) ucharTy [.loc (.blk 0 0) [], .val (.int 7) incA]) (memB gccS1) r' m' := by
  intro h
  cases h with
  | assign _ hacc _ hs hcl =>
    have : accessOf X.L.target sByteE.ty = some (.int 1 false, 1) := rfl
    rw [this] at hacc; cases hacc
    cases hs with
    | mk hr _ _ _ =>
      cases hr with
      | blk => exact hcl (by unfold WriteClash; decide)
  | assignNullptr _ hn => cases hn

/-- **`*(unsigned char *)&s = (s.a++, 7)` is defined**: the comma settles
the increment, so the store steps. So does `((unsigned char *)&s)[1] =
s.a++`, a store to byte 1, which holds no bit of `a`. -/
theorem bf_byte_store_comma_ok :
    (∃ m', Red X (.op (.assign sByteE rhsE) ucharTy [.loc (.blk 0 0) [], .val (.int 7) incA.settle]) (memB gccS1)
      (.val (.int 7) (incA.settle ++ [⟨true, 0, 0, 1, false, false, true⟩])) m') ∧
    (∃ m', Red X (.op (.assign sByteE rhsE) ucharTy [.loc (.blk 0 1) [], .val (.int 7) incA]) (memB gccS1)
      (.val (.int 7) (incA ++ [⟨true, 0, 1, 1, false, false, true⟩])) m') :=
  ⟨⟨_, .assign (c := .int 1 false) (al := 1) rfl rfl (noConflict_nil_left _)
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl rfl) (by unfold WriteClash; decide)⟩,
    ⟨_, .assign (c := .int 1 false) (al := 1) rfl rfl (noConflict_nil_left _)
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl rfl) (by unfold WriteClash; decide)⟩⟩

/-- **`((unsigned char *)&s)[s.a++ - 1]` with `s.a` one is undefined**:
the character read of byte 0 is a value computation unsequenced with the
pending store to `a` in its designator (`Red.load`'s `WriteClash`, by
bit). -/
theorem load_byte_bf_clash_ub (r' : RExpr) (m' : Mem) :
    ¬ Red X (.op (.conv .lvalue sByteE false false) ucharTy [.loc (.blk 0 0) incA]) (memB gccS1) r' m' := by
  intro h
  cases h with
  | load _ hacc hl hc =>
    have : accessOf X.L.target sByteE.ty = some (.int 1 false, 1) := rfl
    rw [this] at hacc; cases hacc
    cases hl with
    | mk hr _ _ => cases hr with
      | blk => exact hc (by unfold WriteClash; decide)
  | loadNullptr _ ht => cases ht
  | loadAgg _ _ hc => exact nomatch hc

/-- **`u.c = u.a++` is defined** for the union `U2`: the store to the
character member `c` is a member access (`repr` false), another object
than `a`, so it does not clash with the pending increment of `a`, though
their storage overlaps (C17 6.5p2). The result follows the semantics'
order of the two stores (*Known imprecisions*, *Overlapping members of a
union*). A store through a character view of the byte does clash. -/
theorem union_member_store_defined :
    ¬ WriteClash (bfFoot u2A false 0 0 ++ bfFoot u2A true 0 0) ⟨true, 0, 0, 1, false, false, false⟩ ∧
      ¬ WriteClash [⟨true, 0, 0, 1, false, false, false⟩] (bfTouch u2A true 0 0) ∧
      WriteClash (bfFoot u2A false 0 0 ++ bfFoot u2A true 0 0) (charW 0) := by
  decide

end VerifiedCC.C.SemTestsBitFoot
