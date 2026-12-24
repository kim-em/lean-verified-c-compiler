/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsBitfields

/-!
# Regression tests of the C semantics: bit-level footprints

Unsequenced accesses that involve a bit-field are compared by bit
(docs/C-SEMANTICS.md, *Bit-fields*, *Unsequenced accesses*; `bfTouch`,
`aggBits`, `aggBitWrites`). A bit-field is a scalar object of its own
(C17 6.5p2 speaks of "the same scalar object"; the memory location of
3.14 concerns data races between threads; distinct declared members are
distinct objects, whatever their storage), so a bit-field access
conflicts with:

* an access to the same bit-field, one of the two a write
  (`bf_same_field_conflict`);
* a whole access to the structure or union holding it, one of the two a
  write: `g(s, s.b = 1)` and `g(s = t, s.a)` (`agg_bf_conflict`), and
  `s[(s[0] = t).e - 120].a` through `Red.bfLoad` (`bf_load_agg_store_clash`);

and with nothing else:

* two distinct bit-fields: two fields of one byte, of one memory
  location in different storage units, separated by a zero-width
  bit-field (`bf_distinct_fields_defined`), or overlapping in a union
  (`bf_union_overlap_defined`; with the same layout they are compared as
  one, a known imprecision, `bf_union_same_layout_conflict`);
* an overlapping member of a union, bit-field or not
  (`union_member_bf_defined`, `union_member_store_defined`,
  `union_member_bf_steps`);
* a model choice, more defined than C: a character access to a byte
  holding it, in either direction (`bit_char_defined`), which the
  semantics cannot tell from an access to a declared character member
  through a pointer (`union_member_ptr_defined`): the ordinary store
  `*(unsigned char *)&s = s.a++` steps (`bf_byte_store_defined`), as does
  the load `((unsigned char *)&s)[s.a++ - 1]` (`load_byte_bf_defined`)
  and a compound literal's field initialisation against a character read
  (`lit_bf_char_defined`). docs/C-SEMANTICS.md, *Known imprecisions*,
  *Character accesses to a bit-field's bytes*, names the reordering
  this forbids.

The layouts are the frontend's (`frontend_layouts`), with `struct S1` of
`SemTestsBitfields` for the rest.
-/

namespace VerifiedCC.C.SemTestsBitFoot

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy)
open VerifiedCC.C.SemTestsBitfields (bfA bfB bfC bfD bfF bfU uintTy s1Ty X memB gccS1 charW charR parse
  compNamed expectEq sE ex fE bfL uE uAssign afterStore uMembers blkB noConflict_nil exposeFrags_ints
  s1Members bfRead_ints bf_load_redex bfAt)
open VerifiedCC.C.SemTests (plusNode blk0)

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

/-! ### The same bit-field, and whole accesses -/

/-- **`(s.a = 1) + s.a` and `(s.a = 1) + (s.a = 2)` are undefined**
(C17 6.5p2), for `d`, which straddles bytes 1 to 6, as for `a`; two reads
are not, nor are accesses to the same field of another object or of
another structure in the same block. -/
theorem bf_same_field_conflict :
    Conflict (bfFoot bfA true 0 0) (bfFoot bfA false 0 0) ∧
      Conflict (bfFoot bfA true 0 0) (bfFoot bfA true 0 0) ∧
      Conflict (bfFoot bfD false 0 0) (bfFoot bfD true 0 0) ∧
      ¬ Conflict (bfFoot bfA false 0 0) (bfFoot bfA false 0 0) ∧
      ¬ Conflict (bfFoot bfA true 0 0) (bfFoot bfA true 1 0) ∧
      ¬ Conflict (bfFoot bfA true 0 0) (bfFoot bfA true 0 16) := by
  decide

set_option maxRecDepth 8000 in
/-- **A whole access to the structure conflicts with an unsequenced
access to a bit-field of it, one of the two a write**: `g(s, s.b = 1)`
(`Red.loadAgg`'s bit reads, `aggBits`, against the store to `b`) and
`g(s = t, s.f)` (`Red.assignAgg`'s bit writes, `aggBitWrites`, against
the read of `f`). The byte entries alone (`aggTouches`) meet no bit; two
reads do not conflict, nor does a whole access to another structure of
the block. So does `f(u.s, u.a = 1)`, `s` a one-byte structure member
of the union `U2`, as a whole access to a structure overlapping an
ordinary member does: a model limitation, since reading `u.s` does not
access `u.a` (docs/C-SEMANTICS.md, *Known imprecisions*, a whole access to
an aggregate member of a union). -/
theorem agg_bf_conflict :
    Conflict (aggBits 0 0 16) (bfFoot bfB true 0 0) ∧
      Conflict (aggBits 0 0 1) (bfFoot u2A true 0 0) ∧
      Conflict (aggBitWrites 0 0 16) (bfFoot bfF false 0 0) ∧
      Conflict (bfFoot bfD true 0 0) (aggBits 0 0 16) ∧
      ¬ Conflict (aggTouches false 0 0 16) (bfFoot bfB true 0 0) ∧
      ¬ Conflict (aggTouches true 0 0 16) (bfFoot bfF false 0 0) ∧
      ¬ Conflict (aggBits 0 0 16) (bfFoot bfB false 0 0) ∧
      ¬ Conflict (aggBits 0 16 16) (bfFoot bfB true 0 0) ∧
      ¬ Conflict (aggBitWrites 0 16 16) (bfFoot bfB false 0 0) := by
  decide

set_option maxRecDepth 8000 in
/-- `agg_bf_conflict`'s whole write for the bits `Red.assignAgg` records
(`aggBitsAt`), through the declared `s`: writes, so the store meets the
read of `f`. -/
theorem agg_bf_conflict_at :
    Conflict (aggBitsAt Mem.empty (.mk (.var (.local "s")) s1Ty .lvalue default) true 0 0 16) (bfFoot bfF false 0 0) := by
  decide

set_option maxRecDepth 8000 in
/-- **`s[(s[0] = t).e - 120].a` with `t.e` 120 (GCC's image) is
undefined**: the load of
`s[0].a` is unsequenced with the pending whole store to `s[0]` in its
designator, which writes `a`'s bits (`aggBitWrites`), so `Red.bfLoad`'s
`BFClash` holds and the load has no step (C17 6.5p2). Settled by a comma
(`s[((s[0] = t), 0)].a`) it steps. The image is `t`'s. -/
theorem bf_load_agg_store_clash :
    RedUB X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy
      [bfL 0 0 intTy (.blk 0 0 .whole) (aggBitWrites 0 0 16 ++ aggTouches true 0 0 16)]) (memB gccS1) ∧
    Red X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy
        [bfL 0 0 intTy (.blk 0 0 .whole) (Footprint.settle (aggBitWrites 0 0 16 ++ aggTouches true 0 0 16))]) (memB gccS1)
      (.val (.int (-1)) (Footprint.settle (aggBitWrites 0 0 16 ++ aggTouches true 0 0 16) ++ bfFoot bfA false 0 0))
      (memB gccS1) := by
  refine ⟨.bitField .refl (bf_load_redex _ _) ?_, Red.bfLoad (bty := intTy) rfl
    (bfAt 0 0 bfA s1Members[0]! .int gccS1 true rfl rfl rfl rfl) (by decide) (bfRead_ints rfl rfl (by decide))⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfLoad _ hat hc _ =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
    rw [e] at hm; cases hm; cases hbf
    exact hc (by decide)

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
distinct scalar objects, whatever their storage), as are those with the
one-bit `c` of `struct S1` laid over them. Each field conflicts with
itself. -/
theorem bf_union_overlap_defined :
    ¬ Conflict (bfFoot u2A true 0 0) (bfFoot u2B false 0 0) ∧
      ¬ Conflict (bfFoot u2B true 0 0) (bfFoot u2A false 0 0) ∧
      ¬ Conflict (bfFoot u2A true 0 0) (bfFoot u2B true 0 0) ∧
      ¬ Conflict (bfFoot { bfC with bitPos := 0, unitOffset := 0 } true 0 0) (bfFoot u2B false 0 0) ∧
      Conflict (bfFoot u2B true 0 0) (bfFoot u2B false 0 0) := by
  decide

/-- **Known imprecision: two bit-fields of a union with the same layout
are compared as one** (docs/C-SEMANTICS.md, *Known imprecisions*, *Union
members of the same size at the same offset*): for `union { unsigned
a:3, b:3; } u`, `(u.a = 1) + u.b` conflicts, their touches being equal,
as on main and as for ordinary members that coincide. -/
theorem bf_union_same_layout_conflict :
    Conflict (bfFoot u2A true 0 0) (bfFoot { u2B with width := 3 } false 0 0) := by
  decide

/-- **`u.a = u.b++` is defined** for `union { unsigned a:3; unsigned b:1;
}`: the pending increment of `b` does not clash with the store to `a`
(`BFClash`; distinct members, C17 6.5p2), unlike `u.a = u.a++`. That the
stored value is read from an overlapping member is 6.5.16.1p3's
restriction, which no scalar assignment checks (docs/C-SEMANTICS.md,
*Known imprecisions*). -/
theorem union_bf_assign_incdec_defined :
    ¬ BFClash (bfFoot { u2A with width := 1 } false 0 0 ++ bfFoot { u2A with width := 1 } true 0 0) u2A 0 0 ∧
      BFClash (bfFoot u2A false 0 0 ++ bfFoot u2A true 0 0) u2A 0 0 := by
  unfold BFClash WriteClash; decide

/-- **A member of a union overlapping a bit-field does not conflict with
it**, in either direction, whatever the member: `((u.i = 2) != 0) + u.a`
and `(u.a = 1) + u.i` (the wider `i`), `(u.a = 1) + u.c` and `(u.c = 1) +
u.a` (the character member `c`): distinct objects (C17 6.5p2, 6.2.5p20).
Nor, a model choice, does a character view of the union's byte
(`(u.a = 1) + *(unsigned char *)&u`, `bit_char_defined`). -/
theorem union_member_bf_defined :
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false, .plain⟩] (bfFoot u2A false 0 0) ∧
      ¬ Conflict (bfFoot u2A true 0 0) [⟨false, 0, 0, 4, false, false, false, .plain⟩] ∧
      ¬ Conflict (bfFoot u2A true 0 0) [⟨false, 0, 0, 1, false, false, false, .plain⟩] ∧
      ¬ Conflict [⟨true, 0, 0, 1, false, false, false, .plain⟩] (bfFoot u2A false 0 0) ∧
      ¬ Conflict (bfFoot u2A true 0 0) [charR 0] ∧ ¬ Conflict [charW 0] (bfFoot u2B false 0 0) := by
  decide

/-! ### Character accesses: a model choice -/

/-- **A character access to a byte holding a bit-field does not conflict
with an access to the field**, in either direction: `(s.a = 1) +
*(unsigned char *)&s`, `s.a + (*(unsigned char *)&s = 2)`, `(s.a = 1) +
(*(unsigned char *)&s = 2)`, and the bytes of `d` (1 to 6) and `f`
(9). More defined than C (docs/C-SEMANTICS.md, *Known imprecisions*,
*Character accesses to a bit-field's bytes*). -/
theorem bit_char_defined :
    ¬ Conflict (bfFoot bfA true 0 0) [charR 0] ∧ ¬ Conflict [charR 0] (bfFoot bfA true 0 0) ∧
      ¬ Conflict (bfFoot bfA false 0 0) [charW 0] ∧ ¬ Conflict (bfFoot bfA true 0 0) [charW 0] ∧
      ¬ Conflict (bfFoot bfD true 0 0) [charR 1] ∧ ¬ Conflict (bfFoot bfD false 0 0) [charW 6] ∧
      ¬ Conflict (bfFoot bfF true 0 0) [charW 9] ∧
      ¬ Conflict (bfFoot bfA true 0 0) [⟨false, 0, 0, 4, false, false, true, .plain⟩] := by
  decide

/-- **A compound literal's field initialisation does not conflict with an
unsequenced character read of its byte** through a pointer to an earlier
instance of the literal (`bfInitFoot`, the model choice of
`bit_char_defined`); a read of the field does. -/
theorem lit_bf_char_defined :
    ¬ Conflict (bfInitFoot bfA 0 0) [charR 0] ∧ Conflict (bfInitFoot bfA 0 0) (bfFoot bfA false 0 0) := by
  decide

def ucharTy : QualType := .mk (.int .uchar) {} none

/-- `*(unsigned char *)&s`: a character lvalue that may be the
representation of another object (`lvRepr`). -/
def sByteE : Ast.Expr :=
  let pc : QualType := .mk (.pointer ucharTy) {} none
  .mk (.deref (.mk (.conv .pointerToPointer
      (.mk (.addrOf sE) (.mk (.pointer s1Ty) {} none) .rvalue default) true false []) pc .rvalue default) true)
    ucharTy .lvalue default

theorem sByteE_repr : lvRepr sByteE = true := by decide

/-- The right operand `s.a++` (or `(s.a++, 1)`, settled), of type
`unsigned char` after its conversion: `s.a` was one. -/
def rhsE : Ast.Expr := .mk (.intConst 1) ucharTy .rvalue default

/-- GCC's image of `struct S1` (`gccS1`) with `a` two, as `s.a++` leaves
it from one (bits 0 to 2 of byte 0). -/
def incS1 : List Nat := 58 :: gccS1.tail

theorem incS1_a : (58 : Nat) % 8 = 2 ∧ 58 / 8 = 63 / 8 := by decide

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

/-- **`*(unsigned char *)&s = s.a++` steps**: the store to byte 0 does not
clash with the pending store to `a` (`Red.assign`'s `WriteClash`), the
model choice of `bit_char_defined` (C17 makes it undefined if the
character lvalue is the representation of `s`, 6.5p2). So do `*(unsigned
char *)&s = (s.a++, 1)`, the increment settled, and `((unsigned char
*)&s)[1] = s.a++`. The state is the one the increment leaves from `s.a`
one (`incS1`), and the value stored its old value. -/
theorem bf_byte_store_defined :
    (∃ m', Red X (.op (.assign sByteE rhsE) ucharTy [.loc (.blk 0 0 .whole) [], .val (.int 1) incA]) (memB incS1)
      (.val (.int 1) (incA ++ [⟨true, 0, 0, 1, false, false, true, .plain⟩])) m') ∧
    (∃ m', Red X (.op (.assign sByteE rhsE) ucharTy [.loc (.blk 0 0 .whole) [], .val (.int 1) incA.settle]) (memB incS1)
      (.val (.int 1) (incA.settle ++ [⟨true, 0, 0, 1, false, false, true, .plain⟩])) m') ∧
    (∃ m', Red X (.op (.assign sByteE rhsE) ucharTy [.loc (.blk 0 1 .whole) [], .val (.int 1) incA]) (memB incS1)
      (.val (.int 1) (incA ++ [⟨true, 0, 1, 1, false, false, true, .plain⟩])) m') :=
  ⟨⟨_, .assign (c := .int 1 false) (al := 1) rfl rfl (noConflict_nil_left _)
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by unfold WriteClash; decide)⟩,
    ⟨_, .assign (c := .int 1 false) (al := 1) rfl rfl (noConflict_nil_left _)
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by unfold WriteClash; decide)⟩,
    ⟨_, .assign (c := .int 1 false) (al := 1) rfl rfl (noConflict_nil_left _)
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by unfold WriteClash; decide)⟩⟩

/-- **`((unsigned char *)&s)[s.a++ - 1]` with `s.a` one steps**: the
character read of byte 0 (58 once `a` is two, `incS1`) does not clash with the
pending store to `a` in its designator (`Red.load`'s `WriteClash`), the
model choice of `bit_char_defined`. -/
theorem load_byte_bf_defined :
    Red X (.op (.conv .lvalue sByteE false false []) ucharTy [.loc (.blk 0 0 .whole) incA]) (memB incS1)
      (.val (.int 58) (incA ++ [⟨false, 0, 0, 1, false, false, true, .plain⟩])) (memB incS1) :=
  .load (c := .int 1 false) (al := 1) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _))
      rfl (.int (ints := [58]) (exposeFrags_ints _ _ (by decide)) (by decide))) (by simp))
    (by unfold WriteClash; decide)

/-- **`u.c = 1 + u.a++` is defined** for the union `U2`: the store to the
character member `c` is a member access, another object than `a`, so it
does not clash with the pending increment of `a`, though their storage
overlaps (C17 6.5p2); nor, a model choice, does a store through a
character view of the byte. The result follows the semantics' order of
the two stores (*Known imprecisions*, *Overlapping members of a union*).
(With `u.c = u.a++` the value stored would also be read from an
overlapping member, which 6.5.16.1p3 restricts separately, *Known
imprecisions*.) -/
theorem union_member_store_defined :
    ¬ WriteClash (bfFoot u2A false 0 0 ++ bfFoot u2A true 0 0) ⟨true, 0, 0, 1, false, false, false, .plain⟩ ∧
      ¬ WriteClash [⟨true, 0, 0, 1, false, false, false, .plain⟩] (bfTouch u2A true 0 0) ∧
      ¬ WriteClash (bfFoot u2A false 0 0 ++ bfFoot u2A true 0 0) (charW 0) := by
  decide

/-- `*q`, `q` an `unsigned char *` variable. -/
def derefQ : Ast.Expr := ex (.deref (.mk (.var (.local "q")) (.mk (.pointer ucharTy) {} none) .rvalue default) false) ucharTy

/-- **`(u.a = 1) + *q` is defined**, with `unsigned char *q = &u.c`, as
C17 defines it (distinct members): `lvRepr` cannot tell `*q` from
`*(unsigned char *)&u`, since a pointer value does not record the member
it was taken from, and neither conflicts with the bit-field
(`bit_char_defined`). -/
theorem union_member_ptr_defined :
    lvRepr derefQ = true ∧ ¬ Conflict (bfFoot u2A true 0 0) [⟨false, 0, 0, 1, false, false, lvRepr derefQ, .plain⟩] := by
  decide

/-! ### Overlapping members of a union, through the reduction rules -/

/-- `p->raw`, `p` of type `union U *` (`SemTestsBitfields.uComp`: `unsigned
a:3; unsigned char raw;`): a declared member, not a character view. -/
def rawE : Ast.Expr := ex (.member uE 3 1) ucharTy

/-- **`(p->a = 5) + p->raw` steps** (C17 6.5p2: distinct members): the
store to the bit-field (`Red.bfAssign`) and the read of the character
member (`Red.load`, whose touch is a member access, `lvRepr` false) give
footprints that do not conflict, and the addition steps (`Red.arith`),
in the order that stores first (the other order is
`union_member_bf_steps_read_first`; docs/C-SEMANTICS.md, *Known
imprecisions*, *Overlapping members of a union*). -/
theorem union_member_bf_steps :
    lvRepr rawE = false ∧
    Red X uAssign (memB [0xf8]) (.val (.int 5) (bfFoot bfU true 0 0)) (afterStore [0xf8] bfU 5 [0]) ∧
    Red X (.op (.conv .lvalue rawE false false []) ucharTy [.loc (.blk 0 0 .whole) []]) (afterStore [0xf8] bfU 5 [0])
      (.val (.int 0xfd) ([] ++ [⟨false, 0, 0, 1, false, false, lvRepr rawE, .plain⟩])) (afterStore [0xf8] bfU 5 [0]) ∧
    Red X (.op plusNode intTy [.val (.int 5) (bfFoot bfU true 0 0),
        .val (.int 0xfd) ([] ++ [⟨false, 0, 0, 1, false, false, lvRepr rawE, .plain⟩])]) (afterStore [0xf8] bfU 5 [0])
      (.val (.int 258) (bfFoot bfU true 0 0 ++ ([] ++ [⟨false, 0, 0, 1, false, false, lvRepr rawE, .plain⟩])))
      (afterStore [0xf8] bfU 5 [0]) := by
  have hat : BFAt (X.L.comps X.act.unit) (memB [0xf8]) 3 0 (.blk 0 0 .whole) bfU 0 0 :=
    ⟨uMembers[0]!, 4, .uint, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blkB, blk0]) (fun _ _ => Nat.mod_one _)⟩
  refine ⟨by decide,
    Red.bfAssign (bty := uintTy) (blk := blkB [0xf8]) rfl hat rfl (by bf_writable) (by decide) noConflict_nil
      (Mem.BFWrite.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
    .load (c := .int 1 false) (al := 1) rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _))
        rfl (.int (ints := [0xfd]) (exposeFrags_ints _ _ (by decide)) (by decide))) (by simp))
      (by simp [WriteClash]),
    .arith rfl ?_ (by decide)⟩
  intro i j f g hij hf hg hc
  match i, j with
  | 0, 1 | 1, 0 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
    subst hf hg; revert hc; unfold Conflict; decide
  | 0, 0 | 1, 1 => exact hij rfl
  | _ + 2, _ | _, _ + 2 => simp at hf hg

/-- **The other order: `p->raw` read first** from the same `0xf8` byte,
then the store to `p->a`: the read gives `0xf8`, the store leaves the
same memory as before, and the addition gives 253, where the store-first
order of `union_member_bf_steps` gives 258. Both are results of the
semantics (C17 leaves the order unspecified). -/
theorem union_member_bf_steps_read_first :
    Red X (.op (.conv .lvalue rawE false false []) ucharTy [.loc (.blk 0 0 .whole) []]) (memB [0xf8])
      (.val (.int 0xf8) ([] ++ [⟨false, 0, 0, 1, false, false, lvRepr rawE, .plain⟩])) (memB [0xf8]) ∧
    Red X uAssign (memB [0xf8]) (.val (.int 5) (bfFoot bfU true 0 0)) (afterStore [0xf8] bfU 5 [0]) ∧
    Red X (.op plusNode intTy [.val (.int 5) (bfFoot bfU true 0 0),
        .val (.int 0xf8) ([] ++ [⟨false, 0, 0, 1, false, false, lvRepr rawE, .plain⟩])]) (afterStore [0xf8] bfU 5 [0])
      (.val (.int 253) (bfFoot bfU true 0 0 ++ ([] ++ [⟨false, 0, 0, 1, false, false, lvRepr rawE, .plain⟩])))
      (afterStore [0xf8] bfU 5 [0]) := by
  have hat : BFAt (X.L.comps X.act.unit) (memB [0xf8]) 3 0 (.blk 0 0 .whole) bfU 0 0 :=
    ⟨uMembers[0]!, 4, .uint, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blkB, blk0]) (fun _ _ => Nat.mod_one _)⟩
  refine ⟨.load (c := .int 1 false) (al := 1) rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _))
        rfl (.int (ints := [0xf8]) (exposeFrags_ints _ _ (by decide)) (by decide))) (by simp))
      (by simp [WriteClash]),
    Red.bfAssign (bty := uintTy) (blk := blkB [0xf8]) rfl hat rfl (by bf_writable) (by decide) noConflict_nil
      (Mem.BFWrite.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
    .arith rfl ?_ (by decide)⟩
  intro i j f g hij hf hg hc
  match i, j with
  | 0, 1 | 1, 0 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
    subst hf hg; revert hc; unfold Conflict; decide
  | 0, 0 | 1, 1 => exact hij rfl
  | _ + 2, _ | _, _ + 2 => simp at hf hg

end VerifiedCC.C.SemTestsBitFoot
