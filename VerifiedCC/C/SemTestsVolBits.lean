/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.VolChecks
import VerifiedCCSpec.C.Expr

/-!
# Volatility per bit: the rules' cases

Tests of the rules that judge an access whose designation is lost by
the volatile bits of the block it reaches (`Block.VolBits`: a bit is
volatile when every leaf of the block's declared type holding it is,
C17 6.7.3p7, N1570's p6), and an aggregate access by its candidate
referents (`Block.VolAggAt`):

* `union_overlap_ptr_defined`: `*(int *)&u.v` for `union { volatile int
  v; int i; } u`, through a pointer that designates nothing, touches no
  volatile bit (each is also `i`'s); `union_wholly_volatile_ptr_ub`:
  for a `volatile` union it touches one;
* `bf_beside_vol_ptr_defined`: `p->f` for `struct { unsigned f : 3;
  volatile unsigned g : 3; }`, the two fields in one byte, touches no
  volatile bit (`BFTouch`, by the field's bits `bfMask`);
  `bf_vol_field_ptr_ub`: `p->g` touches one; `bf_union_shared_ptr_defined`:
  `p->v` for `union { volatile unsigned v : 3; unsigned w : 3; }`, whose
  bits `w` also holds, touches none; `bf_union_volatile_ptr_ub`: in a
  `volatile` such union it touches one; `bf_union_alt_ptr_defined`:
  `p->f` for `struct S2 *p` pointing to `u.a` of `union { volatile
  struct S2 a; struct S2 b; } u` touches none (`u.b.f` holds its bits),
  `bf_union_alt_volatile_ub`: in a `volatile` such union it touches one;
  `bf_cross_byte_offset_defined`: a field across two bytes, in a
  structure at offset 4, between volatile neighbours, touches none,
  `bf_cross_byte_neighbour_ub`: the neighbour does;
* `agg_vol_member_ptr_ub`: `*(struct I *)&s.m` for `struct S { volatile
  struct I m; int k; } s`, by a pointer, refers to `m` (the one
  structure or union of its size at the access), volatile;
  `agg_vol_member_off_ptr_ub`: so at offset 4, after an `int`;
  `agg_vol_whole_ptr_ub`: `*(struct S *)&vs` for `volatile struct S vs`;
  `agg_pun_nowhere_defined`: a pun of a size no aggregate at the offset
  has, into a non-volatile object with a volatile member, refers to the
  containing objects, not all volatile, `agg_contain_volatile_ub`: all
  volatile, `agg_no_candidate_defined`: an access no object holds has no
  candidate; `agg_union_same_type_sibling_defined`
  and `agg_union_other_type_sibling_defined`: a union with a non-volatile
  sibling of the access's size at the offset, of the accessed type or of
  another, makes the access defined; `agg_union_wholly_volatile_ub`: in
  a `volatile` union it is undefined;
* `envStatic_no_vol`: a block of the environment's static storage
  (`EnvStatic`, of no declared type, `DeclTy.unknown`) has no volatile
  bit and no candidate referent.

Each statement meets the rule's definition here, where the checks of
`VolFacts` (stated without naming it) are applied.
-/

namespace VerifiedCC.C.SemTestsVolBits

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

def T : Target := Target.x86_64_linux

def intT : QualType := .mk (.int .int) {} none
def vintT : QualType := .mk (.int .int) { volatile := true } none
def uintT : QualType := .mk (.int .uint) {} none
def vuintT : QualType := .mk (.int .uint) { volatile := true } none
def floatT : QualType := .mk (.float .float) {} none
def charT : QualType := .mk (.int .char) {} none
def vlongT : QualType := .mk (.int .long) { volatile := true } none
def doubleT : QualType := .mk (.float .double) {} none

def compT (c : Nat) (v : Bool := false) : QualType := .mk (.composite c) { volatile := v } none

/-- The bit-fields `f` (bits 0 to 2) and `g` (bits 3 to 5) of byte 0. -/
def bfF : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := false }
def bfG : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 3, width := 3, «signed» := false }

/-- `C3`'s bit-fields: `h` (bits 0 to 5), `f` (6 to 9) and `g` (10 to 15). -/
def bfH6 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 6, «signed» := false }
def bfF4 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 6, width := 4, «signed» := false }
def bfG6 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 10, width := 6, «signed» := false }

/-- The unit's table:
0. `union U1 { volatile int v; int i; }`;
1. `struct B { unsigned f : 3; volatile unsigned g : 3; }`;
2. `struct I { int x; }`;
3. `struct S { volatile struct I m; int k; }`;
4. `struct P { int a; volatile int b; }`;
5. `struct K { float f; }`;
6. `union W { volatile struct I a; struct I b; char pad[8]; }`;
7. `union W2 { volatile struct I a; struct K b; char pad[8]; }`;
8. `union UB { volatile unsigned v : 3; unsigned w : 3; }`;
9. `union UL { volatile long v; int i; }`;
10. `struct fv { double d; char c; volatile unsigned char tail[]; }`, 16
   bytes, `tail` at 9;
11. `struct S2 { unsigned f : 3; }`;
12. `union UA { volatile struct S2 a; struct S2 b; }`;
13. `struct C3 { volatile unsigned h : 6; unsigned f : 4; volatile unsigned g : 6; }`,
  `f` in bits 6 and 7 of byte 0 and 0 and 1 of byte 1, beside `h` and `g`;
14. `struct O { volatile int pad; struct C3 c; }`, `c` at offset 4;
15. `struct SK { int k; volatile struct I m; }`, `m` at offset 4. -/
def comps : Array Composite :=
  #[{ tag := some "U1", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "v", type := vintT, offset := 0, align := 4 },
        { name := some "i", type := intT, offset := 0, align := 4 }] },
    { tag := some "B", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "f", type := uintT, offset := 0, bitField := some bfF, align := 4 },
        { name := some "g", type := vuintT, offset := 0, bitField := some bfG, align := 4 }] },
    { tag := some "I", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false, members := #[{ name := some "x", type := intT, offset := 0, align := 4 }] },
    { tag := some "S", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "m", type := compT 2 true, offset := 0, align := 4 },
        { name := some "k", type := intT, offset := 4, align := 4 }] },
    { tag := some "P", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "a", type := intT, offset := 0, align := 4 },
        { name := some "b", type := vintT, offset := 4, align := 4 }] },
    { tag := some "K", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false, members := #[{ name := some "f", type := floatT, offset := 0, align := 4 }] },
    { tag := some "W", isUnion := true, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "a", type := compT 2 true, offset := 0, align := 4 },
        { name := some "b", type := compT 2, offset := 0, align := 4 },
        { name := some "pad", type := .mk (.array charT (.fixed 8)) {} none, offset := 0, align := 1 }] },
    { tag := some "W2", isUnion := true, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "a", type := compT 2 true, offset := 0, align := 4 },
        { name := some "b", type := compT 5, offset := 0, align := 4 },
        { name := some "pad", type := .mk (.array charT (.fixed 8)) {} none, offset := 0, align := 1 }] },
    { tag := some "UB", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "v", type := vuintT, offset := 0, bitField := some bfF, align := 4 },
        { name := some "w", type := uintT, offset := 0, bitField := some bfF, align := 4 }] },
    { tag := some "UL", isUnion := true, size := 8, align := 8, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "v", type := vlongT, offset := 0, align := 8 },
        { name := some "i", type := intT, offset := 0, align := 4 }] },
    { tag := some "fv", isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := true,
      packed := false,
      members := #[{ name := some "d", type := doubleT, offset := 0, align := 8 },
        { name := some "c", type := charT, offset := 8, align := 1 },
        { name := some "tail", type := .mk (.array (.mk (.int .uchar) { volatile := true } none) .incomplete) {} none,
          offset := 9, align := 1 }] },
    { tag := some "S2", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false, members := #[{ name := some "f", type := uintT, offset := 0, bitField := some bfF, align := 4 }] },
    { tag := some "UA", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "a", type := compT 11 true, offset := 0, align := 4 },
        { name := some "b", type := compT 11, offset := 0, align := 4 }] },
    { tag := some "C3", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "h", type := vuintT, offset := 0, bitField := some bfH6, align := 4 },
        { name := some "f", type := uintT, offset := 0, bitField := some bfF4, align := 4 },
        { name := some "g", type := vuintT, offset := 0, bitField := some bfG6, align := 4 }] },
    { tag := some "O", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "pad", type := vintT, offset := 0, align := 4 },
        { name := some "c", type := compT 13, offset := 4, align := 4 }] },
    { tag := some "SK", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "k", type := intT, offset := 0, align := 4 },
        { name := some "m", type := compT 2 true, offset := 4, align := 4 }] }]

def prog : Program where
  target := "x86_64-linux"
  composites := comps
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def X : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [prog] },
    { unit := 0, fn := default, body := default, locals := fun _ => none, va := none }⟩

/-- A live block of `size` bytes, of the declared type `t` of the unit. -/
def vb (size : Nat) (t : QualType) : Block :=
  { size, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit,
    ty := .declared { target := T, unit := 0, comps, enums := #[], type := t } }

/-- `*p`, for a pointer local `p` to `t`: it designates nothing. -/
def starP (t : QualType) : Ast.Expr :=
  let pt : QualType := .mk (.pointer t) {} none
  .mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) pt .lvalue default) false false []) pt .rvalue default) false)
    t .lvalue default

/-! ### A union's overlapping members -/

/-- **`*(int *)&u.v` through a pointer touches no volatile bit** of
`union U1 { volatile int v; int i; } u`: each bit of `v` is also `i`'s,
which is not volatile, so it is not one (`Block.VolatileAt`), and the
access is defined (C17 6.7.3p6 asks the object the lvalue refers to be
volatile; here it may be `i`). -/
theorem union_overlap_ptr_defined : ¬ VolTouch X (some (starP intT)) (vb 4 (compT 0)) 0 4 (fun _ => 255) :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- **In a `volatile` union it touches one**: every leaf is volatile. -/
theorem union_wholly_volatile_ptr_ub : VolTouch X (some (starP intT)) (vb 4 (compT 0 true)) 0 4 (fun _ => 255) :=
  Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)

/-! ### Bit-fields in one byte -/

/-- **`p->f` beside the volatile bit-field `g` of its byte touches no
volatile bit**: the access is of `f`'s bits (`bfMask`), not the byte. -/
theorem bf_beside_vol_ptr_defined : ¬ BFTouch X (starP (compT 1)) 1 0 (vb 4 (compT 1)) bfF 0 :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- **`p->g` touches one**: bit 3 of byte 0, `g`'s. -/
theorem bf_vol_field_ptr_ub : BFTouch X (starP (compT 1)) 1 1 (vb 4 (compT 1)) bfG 0 :=
  Block.volBits_of_volAtB 0 3 (by decide) (by decide) (by decide) (by decide +kernel)

/-- **`p->v` for the volatile bit-field `v` of `union UB { volatile
unsigned v : 3; unsigned w : 3; }` touches no volatile bit**: bits 0 to
2 are `w`'s too, so none is volatile at every leaf (more defined than
C17, which has the access refer to `v`; docs/C-SEMANTICS.md,
`c17-1048-2`). -/
theorem bf_union_shared_ptr_defined : ¬ BFTouch X (starP (compT 8)) 8 0 (vb 4 (compT 8)) bfF 0 := by
  show ¬ VolFacts.Bits (vb 4 (compT 8)) (0 + bfCoverOff bfF) (bfCoverLen bfF) (bfMask bfF 0)
  rintro ⟨j, k, h1, h2, hm, hv⟩
  have hj : j = 0 := by simp [bfCoverOff, bfCoverLen, bfF] at h1 h2; omega
  subst hj
  have hk : k < 3 := by
    have hd : ∀ k, k < 8 → (bfMask bfF 0 0).getLsbD k = true → k < 3 := by decide
    exact hd k (BitVec.lt_of_getLsbD hm) hm
  obtain ⟨-, hv⟩ := hv
  exact VolFacts.not_volatileAt_of_leaf
    (Leaf.bitField (i := 1) (mb := { name := some "w", type := uintT, offset := 0, bitField := some bfF, align := 4 })
      Sub.self rfl rfl rfl (by omega) (Nat.le_refl _) ⟨rfl, by simp [bfF], by simp [bfF]; omega⟩) rfl hv

/-- **In a `volatile` union of them it touches one.** -/
theorem bf_union_volatile_ptr_ub : BFTouch X (starP (compT 8)) 8 0 (vb 4 (compT 8 true)) bfF 0 :=
  Block.volBits_of_volAtB 0 0 (by decide) (by decide) (by decide) (by decide +kernel)

/-- **`bfMask` gives no bits before the field's first byte**: for `g` of
a structure at offset 4, byte 3 (`4 + bfCoverOff bfG - 1`). -/
theorem bfMask_before_cover : bfMask bfG 4 (4 + bfCoverOff bfG - 1) = 0 := by decide

/-- **So for a field whose bits start in its unit's second byte**: `g` of
`struct C3` (bits 10 to 15, `bfCoverOff` 1) at offset 4 has no bits in
byte 4, the structure's first (`j = o`), nor in byte 3, and bits 2 to 7
of byte 5. -/
theorem bfMask_before_cover_off :
    bfCoverOff bfG6 = 1 ∧ bfMask bfG6 4 4 = 0 ∧ bfMask bfG6 4 3 = 0 ∧ bfMask bfG6 4 5 = 0xFC := by decide

/-! ### Bits a non-volatile leaf also holds -/

/-- **A character access through a pointer to byte 4 of `v` in `union
UL { volatile long v; int i; } u` touches no volatile bit**: `i` holds
no byte there, but its alternative makes the byte a union
representation byte (`Leaf.unionRepr`), not volatile (more defined than
C17, which has the access refer to `v`; docs/C-SEMANTICS.md,
`c17-1048-5`). -/
theorem union_longer_member_ptr_defined : ¬ VolTouch X (some (starP charT)) (vb 8 (compT 9)) 4 1 (fun _ => 255) := by
  show ¬ VolFacts.Bits (vb 8 (compT 9)) 4 1 (fun _ => 255)
  rintro ⟨j, k, h1, h2, hm, hv⟩
  have hj : j = 4 := by omega
  subst hj
  have hk := BitVec.lt_of_getLsbD hm
  obtain ⟨-, hv⟩ := hv
  have hn : ∀ k < 8, ¬ VolFacts.memberHasBitB { target := T, unit := 0, comps, enums := #[], type := compT 9 }
      { name := some "i", type := intT, offset := 0, align := 4 } 4 k = true := by decide
  exact VolFacts.not_volatileAt_of_leaf
    (Leaf.unionRepr (mb := { name := some "i", type := intT, offset := 0, align := 4 }) Sub.self rfl rfl
      (Nat.zero_le _) (by decide) hk (Array.mem_toList_iff.1 (List.Mem.tail _ (List.Mem.head _))) (Or.inl rfl)
      (fun h => hn k hk (VolFacts.memberHasBit_iff.1 h))) rfl hv

/-- **In a `volatile` such union it touches one.** -/
theorem union_longer_member_vol_ptr_ub : VolTouch X (some (starP charT)) (vb 8 (compT 9 true)) 4 1 (fun _ => 255) :=
  Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)

/-- **A character access through a pointer to `tail[0]` of `struct fv
{ double d; char c; volatile unsigned char tail[]; }`, in a block of the
structure's 16 bytes, touches no volatile bit**: byte 9 is `tail[0]`'s
(`Sub.famElem`) and also the structure's padding (`Leaf.pad`, no member
holds it in the type's own layout), which is not volatile (more defined
than C17, which has the access refer to `tail[0]`; docs/C-SEMANTICS.md,
`c17-1048-6`). -/
theorem fam_pad_ptr_defined : ¬ VolTouch X (some (starP charT)) (vb 16 (compT 10)) 9 1 (fun _ => 255) := by
  show ¬ VolFacts.Bits (vb 16 (compT 10)) 9 1 (fun _ => 255)
  rintro ⟨j, k, h1, h2, hm, hv⟩
  have hj : j = 9 := by omega
  subst hj
  have hk := BitVec.lt_of_getLsbD hm
  obtain ⟨-, hv⟩ := hv
  have hn : ∀ k < 8, ∀ mb ∈ (comps[10]!).members.toList,
      ¬ VolFacts.memberHasBitB { target := T, unit := 0, comps, enums := #[], type := compT 10 } mb 9 k = true := by
    decide
  exact VolFacts.not_volatileAt_of_leaf
    (Leaf.pad Sub.self rfl rfl (Nat.zero_le _) (by decide) hk
      (fun mb hmb h => hn k hk mb (Array.mem_toList_iff.2 hmb) (VolFacts.memberHasBit_iff.1 h))) rfl hv

/-- **`p->f` for `struct S2 *p` pointing to `u.a`, of `union UA {
volatile struct S2 a; struct S2 b; } u`, touches no volatile bit**: the
lvalue's type is not volatile, its designation is lost, and each bit of
`f`'s is `u.b.f`'s too, not volatile, so the access is judged defined
(more defined than C17, which has it refer to `u.a.f`, 6.7.3p7). -/
theorem bf_union_alt_ptr_defined : ¬ BFTouch X (starP (compT 11)) 11 0 (vb 4 (compT 12)) bfF 0 := by
  show ¬ VolFacts.Bits (vb 4 (compT 12)) (0 + bfCoverOff bfF) (bfCoverLen bfF) (bfMask bfF 0)
  rintro ⟨j, k, h1, h2, hm, hv⟩
  have hj : j = 0 := by simp [bfCoverOff, bfCoverLen, bfF] at h1 h2; omega
  subst hj
  have hk : k < 3 := by
    have hd : ∀ k, k < 8 → (bfMask bfF 0 0).getLsbD k = true → k < 3 := by decide
    exact hd k (BitVec.lt_of_getLsbD hm) hm
  obtain ⟨-, hv⟩ := hv
  have hb : Sub .empty { target := T, unit := 0, comps, enums := #[], type := compT 12 } 4 ([] ++ [.member 12 1]) (0 + 0)
      (compT 11) ((compT 11).quals.union (compT 12).quals) :=
    Sub.member (mb := { name := some "b", type := compT 11, offset := 0, align := 4 }) Sub.self rfl rfl rfl
  exact VolFacts.not_volatileAt_of_leaf
    (Leaf.bitField (i := 0) (mb := { name := some "f", type := uintT, offset := 0, bitField := some bfF, align := 4 })
      hb rfl rfl rfl (by omega) (Nat.le_refl _) ⟨rfl, by simp [bfF], by simp [bfF]; omega⟩) rfl hv

/-- **In a `volatile union UA` it touches one**: both alternatives'
`f` bits are volatile. -/
theorem bf_union_alt_volatile_ub : BFTouch X (starP (compT 11)) 11 0 (vb 4 (compT 12 true)) bfF 0 :=
  Block.volBits_of_volAtB 0 0 (by decide) (by decide) (by decide) (by decide +kernel)

/-- **A field across two bytes, in a structure at a nonzero offset, is
judged by its bits there**: `p->f` for `struct C3 *p` pointing to `o.c`
of `struct O { volatile int pad; struct C3 c; } o` reads bits 6 and 7
of byte 4 and bits 0 and 1 of byte 5, none volatile, though `h` holds
the rest of byte 4, `g` the rest of byte 5, and `pad` bytes 0 to 3: the
access's offset, first byte and second byte's mask each tell. -/
theorem bf_cross_byte_offset_defined : ¬ BFTouch X (starP (compT 13)) 13 1 (vb 8 (compT 14)) bfF4 4 :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- **`p->g` there touches one**: bit 2 of byte 5, `g`'s first. -/
theorem bf_cross_byte_neighbour_ub : BFTouch X (starP (compT 13)) 13 2 (vb 8 (compT 14)) bfG6 4 :=
  Block.volBits_of_volAtB 5 2 (by decide) (by decide) (by decide) (by decide +kernel)

/-! ### Aggregates by their candidate referents -/

/-- **`*(struct I *)&s.m` by a pointer, for `struct S { volatile struct I
m; int k; } s`, refers to `m`**, the one structure or union of 4 bytes at
offset 0 (`s` has 8), volatile: undefined. -/
theorem agg_vol_member_ptr_ub : VolTouchAgg X none (vb 8 (compT 3)) 0 4 :=
  Or.inl (VolFacts.aggExact VolFacts.volDepth (by decide +kernel) (by decide +kernel))

/-- **At a nonzero offset too**: `*(struct I *)&s.m` by a pointer, for
`struct SK { int k; volatile struct I m; } s`, refers to `m`, the one
structure or union of 4 bytes at offset 4, volatile: undefined. -/
theorem agg_vol_member_off_ptr_ub : VolTouchAgg X none (vb 8 (compT 15)) 4 4 :=
  Or.inl (VolFacts.aggExact VolFacts.volDepth (by decide +kernel) (by decide +kernel))

/-- **`*(struct S *)&vs` for `volatile struct S vs`** refers to `vs`,
volatile. -/
theorem agg_vol_whole_ptr_ub : VolTouchAgg X none (vb 8 (compT 3 true)) 0 8 :=
  Or.inl (VolFacts.aggExact VolFacts.volDepth (by decide +kernel) (by decide +kernel))

/-- **A pun of a size no aggregate at the offset has**, 4 bytes at offset
4 of `struct P { int a; volatile int b; } p`: its candidates are the
objects containing it, `p` and `p.b`, not all volatile, so it is defined
(more defined than C17, which leaves the pun undefined by 6.5p7). -/
theorem agg_pun_nowhere_defined : ¬ VolTouchAgg X none (vb 8 (compT 4)) 4 4 :=
  VolFacts.notAggContain VolFacts.volDepth (by decide +kernel) (by decide +kernel)

/-- **In a `volatile struct P` the containing objects are all
volatile**: the same pun, 4 bytes at offset 4, with no structure or
union of its size there, refers to `p` or `p.b`, both volatile, so it
is undefined (`Block.VolAggAt`'s second case). -/
theorem agg_contain_volatile_ub : VolTouchAgg X none (vb 8 (compT 4 true)) 4 4 :=
  Or.inr (VolFacts.aggContain VolFacts.volDepth (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- **An access no object holds has no candidate referent**, so it is
not judged volatile even in a `volatile` block: 4 bytes at offset 6 of
a `volatile struct P`, past its end. -/
theorem agg_no_candidate_defined : ¬ VolTouchAgg X none (vb 8 (compT 4 true)) 6 4 :=
  VolFacts.notAggNone VolFacts.volDepth (by decide +kernel) (by decide +kernel)

/-- **A non-volatile sibling of the accessed type makes the access
defined**: `*(struct I *)&w` for `union W { volatile struct I a; struct I
b; char pad[8]; } w` may refer to `b`. -/
theorem agg_union_same_type_sibling_defined : ¬ VolTouchAgg X none (vb 8 (compT 6)) 0 4 :=
  VolFacts.notAggExact VolFacts.volDepth (by decide +kernel)

/-- **So does one of another type of the same size**: in `union W2 {
volatile struct I a; struct K b; char pad[8]; } w`, `b`, a `struct K`
of 4 bytes, is a candidate, not volatile. -/
theorem agg_union_other_type_sibling_defined : ¬ VolTouchAgg X none (vb 8 (compT 7)) 0 4 :=
  VolFacts.notAggExact VolFacts.volDepth (by decide +kernel)

/-- **In a `volatile` union every candidate is volatile**: undefined. -/
theorem agg_union_wholly_volatile_ub : VolTouchAgg X none (vb 8 (compT 6 true)) 0 4 :=
  Or.inl (VolFacts.aggExact VolFacts.volDepth (by decide +kernel) (by decide +kernel))

/-! ### The environment's static storage -/

/-- **A block of the environment's static storage has no volatile bit
and no candidate referent** (`EnvStatic`: of no declared type,
`DeclTy.unknown`), so no access to it is judged volatile. -/
theorem envStatic_no_vol {blk : Block} (h : EnvStatic blk) (off n : Nat) (mask : Nat → BitVec 8) :
    ¬ blk.VolBits off n mask ∧ ¬ blk.VolAggAt off n := by
  have hty : blk.ty = .unknown := h.2.2.2.2.2.2
  refine ⟨fun ⟨j, k, _, _, _, hv⟩ => ?_, fun hv => ?_⟩
  · unfold Block.VolatileAt at hv; rw [hty] at hv; exact hv
  · unfold Block.VolAggAt at hv; rw [hty] at hv; exact hv

end VerifiedCC.C.SemTestsVolBits
