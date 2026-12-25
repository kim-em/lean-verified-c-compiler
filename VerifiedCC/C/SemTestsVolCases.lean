/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.SemTestsAsm
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.C.SemTestsStructAbi
import VerifiedCC.C.SemTestsDeep
import VerifiedCC.C.VolChecks

/-!
# A non-volatile access to a volatile object: more accesses

Tests of `RedUB.volObj`, `Step.asmVolUB` and the rules beside them (C17 6.7.3p6) beyond those of
`SemTestsVolatile`:

* `intPtrAdd_vol_ub`: GNU `i += p` (`Red.intPtrAdd` reads and writes `i`)
  through a non-volatile lvalue, on a volatile block;
* `nullptr_vol_read_ub`, `nullptr_vol_write_ub`: a read or a write of a
  `nullptr_t` lvalue (`Red.loadNullptr`, `Red.assignNullptr`), at a
  pointer's size (`volAccessOf`);
* `qual_void_trip_designation`: `*(const int *)(const void *)(void *)&u.i`
  is `u.i`, and so is a copy from that pointer (`addrObj`);
  `*(unsigned char *)(void *)&u.i` is its first byte, and
  `*(int *)(void *)(unsigned char *)&u.i` is `u.i` (C17 6.3.2.3p1, p2,
  p7): none touches `u.v`;
* `vol_fnptr_add_not_ub`: GNU `v += &g` with `g` a function, outside the
  slice (`NodeInSlice`), stays a refusal on a volatile object;
* `char_trip_designation`: `*(int *)(unsigned char *)&u.i` is `u.i` (a
  round trip through a character pointer), also with `+ 0` or `&*` at the
  character pointer; `char_trip_arith_not_touch`: with `+ 1 - 1` it is
  judged by the block's bits, and touches none (each bit `u.v` has is
  also `u.i`'s, not volatile); `comma_designation`: `*(0, &u.i)`
  is `u.i` too; `first_member_designation`: `*(int *)&u.s` is `u.s.x`,
  and `first_member_volatile`: `((struct fs *)&o)->x` is in a volatile `o.s`;
  `union_cast_ambiguous_not_touch`: `*(int *)(volatile int *)&u`, which
  two members fit, is judged by the block's bits, and touches none, and
  `union_cast_ambiguous_bits`: touches them when they are volatile;
  `memcpy_union_cast_whole`: a `memcpy` operand `(int *)&u` names all of
  `u`, and touches no volatile bit of it;
  `sign_cast_designation`: `*(unsigned int *)&u.i` is `u.i`;
  `first_member_add0_back`: `((union fsu *)(&u.s + 0))->s.x` is `u.s.x`;
  `first_member_deref_back`: `*(int *)&*&u.s` and `((union fsu *)&u.s)->s.x`
  are `u.s.x`; `first_member_decay_zero_width`: `*(int *)u.a` for an array
  of structures is `u.a[0].x`, `*(int *)(u.a + 1)` `u.a[1].x`, and a
  leading zero-width bit-field is skipped; `named_block_mask`: a named
  object's volatile parts are judged by the block's volatile bits
  (`Block.VolBits`); `enum_compat_cast_not_touch`: `*(unsigned int *)&u.e`
  is judged by the block's bits, and touches none, also when `u` is
  declared `volatile` (`enum_compat_cast_volatile_parent`: not by `u`);
* `array_compat_designation`: `(int (*)[])&uw.a` keeps designating
  `uw.a` (compatible array types, `sameObjTy`), so a copy from it
  touches no volatile object;
* `enum_member_designation`: for `union { enum E e; volatile long v;
  enum E ea[2]; enum E a2[2][2]; } u`,
  `*(unsigned char *)&u.e` is a byte of `u.e` (the enumerated type,
  complete in the unit, has the size of its compatible type,
  `typeSize`), and touches nothing; `VolTouch` asked directly at offset
  5 (the expression `((unsigned char *)&u.e)[5]`, past `u.e`'s four
  bytes and so outside the arithmetic C17 6.5.6p8 allows from `&u.e`,
  stands only for the supplied offset) falls back to the block's bits,
  and touches none
  (each bit of `u.v` there is also `u.ea[1]`'s); and
  `*(unsigned char *)&u.ea[1]` is a byte of element 1 of `enum E ea[2]`
  (`elemLoc` sizes the elements by `typeSize`), and
  `*(unsigned char *)&u.a2[1][0]` one of row 1 of `enum E a2[2][2]`
  (`typeSize` of `enum E [2]`); `volRanges_union_enum`: a volatile
  enumerated member whose entry the table lacks (an unsized test
  fixture) takes a union's every byte, conservatively; with a complete
  entry compatible with `unsigned int` it takes its own four;
* `bf_vol_read_ub`, `bf_member_not_touch`, `bf_shared_byte`: a bit-field
  access (`RedUB.volBitField`) through `(*p).f` to a volatile structure
  is undefined, by the field's bits; `s.f` beside a volatile member `s.v`
  touches nothing, even when the two share a byte (`BFTouch`: the field
  is judged, not the byte); `bf_union_alt_read_ub`: `(*p).f` through a
  `struct s2 *` to `u.a` of a `volatile union { volatile struct s2 a;
  struct s2 b; } u` is undefined, by the bits, and
  `bf_union_alt_read_not_ub`: in a plain such union it is not;
* the designation tests (`subscript_member_not_touch` and the rest in
  `SemTestsVolatile`, `char_trip_designation` and the rest here) judge
  their accesses on a block each of whose bits is volatile
  (`SemTestsVolatile.vB`), so that an access whose designation were lost
  would touch one;
* `agg_vol_ub`: a whole read or assignment of a structure through a
  non-volatile lvalue of a volatile object (`RedUB.volAgg`, by its
  candidate referents, `Block.VolAggAt`);
  `agg_vol_unlaid_not_ub`: an assignment of a structure without a known
  layout stays a refusal; `agg_vol_flex_not_ub`: a whole read of a
  structure with a volatile flexible array member, also in a union's
  member, refers to the structure or union, not volatile;
  `agg_vol_union_member_not_ub`: a copy of a named union is judged by
  the object, not the bytes a member shares with another's volatile tail
  (`VolTouchAgg`), and `union_ptr_copy_flex_not_touch`: one through a
  pointer by its candidate referent, the union;
  `agg_named_bitfield_union_not_touch`: a copy of a named union with a
  bit-field is judged by the object;
* `atomic_vol_expected_ub`: a compare-exchange's `*expected` read
  through a non-volatile lvalue of a volatile object is undefined
  (`AtomicUBSome.volExpected`); `atomic_plain_expected_not_touch`: with a
  plain `expected` it does not apply;
* `volRanges_unnamed_bitfield`: an unnamed volatile bit-field, padding,
  has no volatile bytes;
* `array_qual_designation`: `(const int (*)[2])&uw.a` keeps `uw.a`
  (`arrUnqual`);
* `va_vol_ub`: `va_start`, `va_copy` from and into, `va_arg` and
  `va_end` on a `va_list` whose bytes are volatile (`RedUB.volVa`), and
  `va_arg` of a `double` (`va_vol_double_ub`);
  `va_vol_long_double_not_ub`: `va_arg` of a `long double`, outside the slice,
  stays a refusal;
* `asm_vol_out_ub`, `asm_vol_rw_ub`: an `asm` register output through a
  non-volatile lvalue of a volatile block is undefined: `"=r"` when it
  is stored after the block (`Step.asmRetVolUB`; the block starts, and
  a trap is not undefined), `"+r"` before the block, which reads it
  (`Step.asmVolUB`); `asm_vol_out_entry_not_ub`: no rule makes the
  `"=r"` block's entry undefined; `asm_vol_overlap_not_ub`: overlapping
  register outputs of a volatile object stay a refusal
  (`AsmOutsDisjoint`), and `asm_vol_mixed_not_ub`: so does one with a
  register output of a volatile object (`AsmItemsOK`). The `SemTestsAsm` theorems that a block is stuck or
  not undefined cover the plain blocks (`lv_no_touch`).
-/

namespace VerifiedCC.C.SemTestsVolCases

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTestsVolatile (T L intTy lv rv mem seven zeros resolve4 aligned0 ptrTy XU ui blk idxC ucharTy
  ucPtrTy vdPtrTy)

/-- A block of `size` bytes of `X`'s declaration `t`
(`SemTestsVolatile.uBT`): its volatile bits are `t`'s, which judge the
designation cases where the access names nothing. -/
def cB (X : Ctx) (size : Nat) (t : QualType) : Block :=
  SemTestsVolatile.uBT size (X.L.declTy 0 t)

/-! ### GNU `i += p` -/

def ipaR : RExpr :=
  .op (.intPtrAddAssign (lv intTy) (rv ptrTy) 4 .pointerToInt) intTy [.loc (.blk 0 4 .whole) [], .val (.ptr (.blk 0 0 .whole)) []]

theorem intPtrAdd_vol_ub (a : Act) : RedUB ⟨L, a⟩ ipaR (mem 8 seven SemTestsVolatile.vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- `*(int *)&v += &g` with `g` a function: GNU arithmetic on a function
pointer, which the semantics does not model (`NodeInSlice`). -/
def ipgR : RExpr :=
  .op (.intPtrAddAssign (lv intTy) (.mk (.var (.global "g"))
      (.mk (.pointer (.mk (.function ⟨intTy, [], false, true⟩) {} none)) {} none) .rvalue default) 1 .pointerToInt)
    intTy [.loc (.blk 0 4 .whole) [], .val (.ptr (.blk 0 0 .whole)) []]

/-- **So it stays a refusal on a volatile object**: not undefined
(`RedUB.volObj` asks `RedInSlice`), though it would touch `v`. -/
theorem vol_fnptr_add_not_ub (a : Act) : ¬ RedUB ⟨L, a⟩ ipgR (mem 8 seven SemTestsVolatile.vI2) := by
  intro h
  cases h with
  | placed _ hs => obtain ⟨-, -, -, -, -, q, hq, hf⟩ := hs; cases hq; exact hf _ rfl
  | volObj _ _ _ _ _ _ _ hs =>
    rcases hs with ⟨-, -, -, -, -, q, hq, hf⟩ | hs
    · cases hq; exact hf _ rfl
    · exact hs
  | volAgg ha _ _ hc =>
    simp only [accessed, ipgR, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; cases hc
  | picked hrm hc hpk =>
    obtain ⟨_, _, _, _, ht, ha, -, -, hres⟩ := hc; cases ht; cases ha
    have hres' : Mem.Resolve _ (.blk 0 4 .whole) _ _ _ _ := hres
    cases hres'
    obtain ⟨-, i, -, hu⟩ := hrm.pickAt rfl hpk
    simp only [SemTestsVolatile.blk, seven] at hu; split at hu <;> cases hu
  | _ => (try cases ‹BFRedex _ _ _›) <;>
    simp_all [NullptrRedex, bfAccessed, vaAccessed, ipgR, RExpr.done]

/-! ### `nullptr_t` -/

def nptrTy : QualType := .mk .nullptr {} none
def nload : RExpr := .op (.conv .lvalue (lv nptrTy) false false []) nptrTy [.loc (.blk 0 0 .whole) []]
def nstore : RExpr := .op (.assign (lv nptrTy) (rv nptrTy)) nptrTy [.loc (.blk 0 0 .whole) [], .val (.int 0) []]

/-- Block 0's declared type in the `nullptr_t` tests: `volatile nullptr_t`. -/
def vnTy : DeclTy := SemTests.fixTy (.mk .nullptr { volatile := true } none)

theorem resolve8 {ty : DeclTy} : (mem 8 zeros ty).Resolve (.blk 0 0 .whole) 8 8 0 0 :=
  .blk rfl rfl rfl (by simp [blk]) (aligned0 rfl rfl (by decide))

theorem nullptr_vol_read_ub (a : Act) : RedUB ⟨L, a⟩ nload (mem 8 zeros vnTy) :=
  .volObj rfl rfl (fun h => h) rfl resolve8 rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

theorem nullptr_vol_write_ub (a : Act) : RedUB ⟨L, a⟩ nstore (mem 8 zeros vnTy) :=
  .volObj rfl rfl (fun h => h) rfl resolve8 rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-! ### Updates of a pointer to a VLA through a non-volatile lvalue -/

def vmPtrTy : QualType := .mk (.pointer intTy) {} none

/-- Block 0's declared type, `int (*volatile p)[n]`, with `n`'s hidden
bound object. -/
def vmPDecl : DeclTy :=
  SemTests.fixTy (.mk (.pointer (.mk (.array intTy (.variable "__vla_bound.0")) {} none)) { volatile := true } none)

/-- `(*(int (**)[n])&p) += i` for `int (*volatile p)[n]` (block 0), its
index and element size evaluated: the update's load and store of `p`
are through a non-volatile lvalue of an object defined `volatile`, so
undefined (C17 6.7.3p6, `RedUB.volObj`, `accessed`), also when a call in
the index rules out the early read's `RedUB.earlyVolObj`. -/
theorem vm_ptr_compound_vol_obj_ub (a : Act) (i e : Ast.Expr) :
    RedUB ⟨L, a⟩ (.op (.vmPtrCompoundAssign (lv vmPtrTy) i e false) vmPtrTy
      [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.int 12) []]) (mem 8 zeros vmPDecl) :=
  .volObj rfl rfl (fun h => h) rfl resolve8 rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- ... and so with its read held (`Red.vmCompoundHeld`). -/
theorem vm_ptr_compound_held_vol_obj_ub (a : Act) (i e : Ast.Expr) :
    RedUB ⟨L, a⟩ (.op (.vmPtrCompoundAssign (lv vmPtrTy) i e false) vmPtrTy
      [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg (List.replicate 8 (.int 0))) [], .val (.int 12) []])
      (mem 8 zeros vmPDecl) :=
  .volObj rfl rfl (fun h => h) rfl resolve8 rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- ... and so for `(*(int (**)[n])&p)++`. -/
theorem vm_ptr_incdec_vol_obj_ub (a : Act) (e : Ast.Expr) :
    RedUB ⟨L, a⟩ (.op (.vmPtrIncDec false true (lv vmPtrTy) e) vmPtrTy [.loc (.blk 0 0 .whole) [], .val (.int 12) []])
      (mem 8 zeros vmPDecl) :=
  .volObj rfl rfl (fun h => h) rfl resolve8 rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-! ### Round trips through qualified `void *` -/

def cintTy : QualType := .mk (.int .int) { const := true } none
def cptrIntTy : QualType := .mk (.pointer cintTy) {} none
def cvdPtrTy : QualType := .mk (.pointer (.mk .void { const := true } none)) {} none

def conv (e : Ast.Expr) (t : QualType) : Ast.Expr := .mk (.conv .pointerToPointer e true false []) t .rvalue default
def addrUi : Ast.Expr := .mk (.addrOf ui) ptrTy .rvalue default

/-- `(const int *)(const void *)(void *)&u.i`. -/
def qtrip : Ast.Expr := conv (conv (conv addrUi vdPtrTy) cvdPtrTy) cptrIntTy

/-- `(unsigned char *)(void *)&u.i`. -/
def ucVoid : Ast.Expr := conv (conv addrUi vdPtrTy) ucPtrTy

/-- `(int *)(void *)(unsigned char *)&u.i`: a round trip through a
character pointer and `void *`, two pointers of different pointee types,
neither closing it. -/
def cvTrip : Ast.Expr := conv (conv (conv addrUi ucPtrTy) vdPtrTy) ptrTy

theorem qual_void_trip_designation :
    ¬ VolTouch XU (some (.mk (.deref qtrip true) cintTy .lvalue default)) (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (.mk (.deref ucVoid true) ucharTy .lvalue default)) (SemTestsVolatile.vB 16) 0 1 (fun _ => 255) ∧
      ¬ VolTouch XU (some (.mk (.deref cvTrip true) intTy .lvalue default)) (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧
      addrObj qtrip = some ui ∧ addrObj ucVoid = some ui := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, rfl, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `(int *)(unsigned char *)&u.i`. -/
def ctrip : Ast.Expr := conv (conv addrUi ucPtrTy) ptrTy

/-- `(int *)((unsigned char *)&u.i + 0)`. -/
def ctripAdd0 : Ast.Expr := conv (.mk (.ptrAdd (conv addrUi ucPtrTy) (idxC 0) 1 false) ucPtrTy .rvalue default) ptrTy

/-- `(int *)&*(unsigned char *)&u.i`. -/
def ctripAddr : Ast.Expr :=
  conv (.mk (.addrOf (.mk (.deref (conv addrUi ucPtrTy) true) ucharTy .lvalue default)) ucPtrTy .rvalue default) ptrTy

/-- **A round trip through a character pointer keeps the designation**
(C17 6.3.2.3p7: converted back, the pointer points to `u.i` again):
`*(int *)(unsigned char *)&u.i` is `u.i`, and so is a copy from it; so
are they with a `+ 0` or a `&*` at the character pointer. -/
theorem char_trip_designation :
    ¬ VolTouch XU (some (.mk (.deref ctrip true) intTy .lvalue default)) (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧ addrObj ctrip = some ui ∧
      ¬ VolTouch XU (some (.mk (.deref ctripAdd0 true) intTy .lvalue default)) (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧
      addrObj ctripAdd0 = some ui ∧
      ¬ VolTouch XU (some (.mk (.deref ctripAddr true) intTy .lvalue default)) (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧
      addrObj ctripAddr = some ui := by
  refine ⟨fun h => ?_, rfl, fun h => ?_, rfl, fun h => ?_, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `(0, &u.i)`. -/
def commaUi : Ast.Expr := .mk (.comma (idxC 0) addrUi) ptrTy .rvalue default

/-- **A comma expression keeps the designation** (C17 6.5.17p2: its
value is its right operand's): `*(0, &u.i)` is `u.i`, as `*&u.i` is, and
so is a copy from it: neither touches the bytes `u.v` shares with
`u.i`. -/
theorem comma_designation :
    ¬ VolTouch XU (some (.mk (.deref commaUi true) intTy .lvalue default)) (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (.mk (.deref addrUi true) intTy .lvalue default)) (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧
      addrObj commaUi = some ui ∧ addrObj commaUi = addrObj addrUi := by
  refine ⟨fun h => ?_, fun h => ?_, rfl, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `struct fs { int x; }`, `union fsu { struct fs s; volatile int v; }`
and `struct fo { volatile struct fs s; }`. -/
def fsComps : Array Composite :=
  #[{ tag := some "fs", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false, members := #[{ name := some "x", type := intTy, offset := 0, align := 4 }] },
    { tag := some "fsu", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "s", type := .mk (.composite 0) {} none, offset := 0, align := 4 },
        { name := some "v", type := .mk (.int .int) { volatile := true } none, offset := 0, align := 4 }] },
    { tag := some "fo", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "s", type := .mk (.composite 0) { volatile := true } none, offset := 0, align := 4 }] }]

def fsTy : QualType := .mk (.composite 0) {} none
def fsuTy : QualType := .mk (.composite 1) {} none

def fsP : Program where
  target := "x86_64-linux"
  composites := fsComps
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def Xfs : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [fsP] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "u" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "u", type := fsuTy, align := 4, loc := default }] } }⟩

def foTy : QualType := .mk (.composite 2) {} none

def Xfo : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [fsP] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "o" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "o", type := foTy, align := 4, loc := default }] } }⟩

/-- `(struct fs *)&o`. -/
def fsOfO : Ast.Expr :=
  conv (.mk (.addrOf (.mk (.var (.local "o")) foTy .lvalue default)) (.mk (.pointer foTy) {} none) .rvalue default)
    (.mk (.pointer fsTy) {} none)

/-- `u.s` and `u.s.x`. -/
def uS : Ast.Expr := .mk (.member (.mk (.var (.local "u")) fsuTy .lvalue default) 1 0) fsTy .lvalue default
def uSx : Ast.Expr := .mk (.member uS 0 0) intTy .lvalue default

/-- `(int *)&u.s`. -/
def intOfUS : Ast.Expr := conv (.mk (.addrOf uS) (.mk (.pointer fsTy) {} none) .rvalue default) ptrTy

/-- **A pointer to a structure, converted, keeps the designation**
(C17 6.7.2.1p15: it points to the initial member): `*(int *)&u.s` is
`u.s.x`, which is not volatile, though `u.v` shares its bytes; a copy
from `(int *)&u.s` copies from `u.s`. -/
theorem first_member_designation :
    ¬ VolTouch Xfs (some (.mk (.deref intOfUS true) intTy .lvalue default)) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧
      ¬ VolTouch Xfs (some uSx) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧ addrObj intOfUS = some uS := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `(int *)&*&u.s`, `((union fsu *)&u.s)->s.x`. -/
def intOfDerefUS : Ast.Expr :=
  conv (.mk (.addrOf (.mk (.deref (.mk (.addrOf uS) (.mk (.pointer fsTy) {} none) .rvalue default) true) fsTy .lvalue default))
    (.mk (.pointer fsTy) {} none) .rvalue default) ptrTy
def backUSx : Ast.Expr :=
  .mk (.member (.mk (.member (.mk (.deref (conv (.mk (.addrOf uS) (.mk (.pointer fsTy) {} none) .rvalue default)
    (.mk (.pointer fsuTy) {} none)) true) fsuTy .lvalue default) 1 0) fsTy .lvalue default) 0 0) intTy .lvalue default

/-- `((union fsu *)&u.s.x)->s.x`. -/
def back2USx : Ast.Expr :=
  .mk (.member (.mk (.member (.mk (.deref (conv (.mk (.addrOf uSx) ptrTy .rvalue default)
    (.mk (.pointer fsuTy) {} none)) true) fsuTy .lvalue default) 1 0) fsTy .lvalue default) 0 0) intTy .lvalue default

/-- `((union fsu *)&*&u.s.x)->s.x` and `((struct fs *)(const union fsu *)&u)->x`. -/
def back3USx : Ast.Expr :=
  .mk (.member (.mk (.member (.mk (.deref (conv (.mk (.addrOf (.mk (.deref (.mk (.addrOf uSx) ptrTy .rvalue default) true)
    intTy .lvalue default)) ptrTy .rvalue default) (.mk (.pointer fsuTy) {} none)) true) fsuTy .lvalue default) 1 0) fsTy
    .lvalue default) 0 0) intTy .lvalue default
def fsOfCU : Ast.Expr :=
  .mk (.member (.mk (.deref (conv (conv (.mk (.addrOf (.mk (.var (.local "u")) fsuTy .lvalue default))
    (.mk (.pointer fsuTy) {} none) .rvalue default) (.mk (.pointer (.mk (.composite 1) { const := true } none)) {} none))
    (.mk (.pointer fsTy) {} none)) true) fsTy .lvalue default) 0 0) intTy .lvalue default

/-- **So through `&*`, and back to the union** (6.7.2.1p15, p16):
`*(int *)&*&u.s` is `u.s.x`, and so are `((union fsu *)&u.s)->s.x`, a
pointer to a member converted to point to its union, and
`((union fsu *)&u.s.x)->s.x`, to the union it is the initial member of,
also through `&*` (`((union fsu *)&*&u.s.x)->s.x`, 6.5.3.2p3), and
`((struct fs *)(const union fsu *)&u)->x`, through a qualification
conversion (6.3.2.3p2); neither touches
`u.v`'s bytes. A copy from `(int *)(const struct fs *)&u.s` is from
`u.s`, and one from `(struct fs *)&u.s.x` names no object
(`addrObjP` has no composite table to tell the member's offset), so it
is judged by the block's bits, and so is one from `(union fsu *)&u.s`,
which may point to an enclosing or an inner object (the intake refuses
the union). -/
theorem first_member_deref_back :
    ¬ VolTouch Xfs (some (.mk (.deref intOfDerefUS true) intTy .lvalue default)) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧
      ¬ VolTouch Xfs (some backUSx) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧
      ¬ VolTouch Xfs (some back2USx) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧
      ¬ VolTouch Xfs (some back3USx) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧
      ¬ VolTouch Xfs (some fsOfCU) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧ addrObj intOfDerefUS = some uS ∧
      addrObj (conv (.mk (.addrOf uSx) ptrTy .rvalue default) (.mk (.pointer fsTy) {} none)) = none ∧
      addrObj (conv (.mk (.addrOf uS) (.mk (.pointer fsTy) {} none) .rvalue default) (.mk (.pointer fsuTy) {} none)) = none ∧
      addrObj (conv (conv (.mk (.addrOf uS) (.mk (.pointer fsTy) {} none) .rvalue default)
        (.mk (.pointer (.mk (.composite 0) { const := true } none)) {} none)) ptrTy) = some uS := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, rfl, rfl, rfl, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `((union fsu *)(&u.s + 0))->s.x`. -/
def back0USx : Ast.Expr :=
  .mk (.member (.mk (.member (.mk (.deref (conv (.mk (.ptrAdd (.mk (.addrOf uS) (.mk (.pointer fsTy) {} none) .rvalue default)
    (idxC 0) 4 false) (.mk (.pointer fsTy) {} none) .rvalue default) (.mk (.pointer fsuTy) {} none)) true) fsuTy .lvalue default)
    1 0) fsTy .lvalue default) 0 0) intTy .lvalue default

/-- **So through `+ 0`** (6.5.6p8: `&u.s + 0` is `&u.s`):
`((union fsu *)(&u.s + 0))->s.x` is `u.s.x`, and touches nothing. -/
theorem first_member_add0_back : ¬ VolTouch Xfs (some back0USx) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

def bfZ0 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 0, «signed» := true }

/-- `union fsa { struct fs a[2]; volatile long v; }`, `struct zb { int : 0;
int x; }` and `union zbu { struct zb s; volatile int v; }`. -/
def faComps : Array Composite :=
  fsComps ++
  #[{ tag := some "fsa", isUnion := true, size := 8, align := 8, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "a", type := .mk (.array fsTy (.fixed 2)) {} none, offset := 0, align := 4 },
        { name := some "v", type := .mk (.int .long) { volatile := true } none, offset := 0, align := 8 }] },
    { tag := some "zb", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := none, type := intTy, offset := 0, align := 4, bitField := some bfZ0 },
        { name := some "x", type := intTy, offset := 0, align := 4 }] },
    { tag := some "zbu", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "s", type := .mk (.composite 4) {} none, offset := 0, align := 4 },
        { name := some "v", type := .mk (.int .int) { volatile := true } none, offset := 0, align := 4 }] }]

def faP : Program := { fsP with composites := faComps }

def Xfa (t : QualType) : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [faP] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "u" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "u", type := t, align := 4, loc := default }] } }⟩

/-- `*(int *)u.a` and `*(int *)&u.s`, for `union fsa u` and `union zbu u`. -/
def faTy : QualType := .mk (.composite 3) {} none
def zbuTy : QualType := .mk (.composite 5) {} none
def intOfUa : Ast.Expr :=
  .mk (.deref (conv (.mk (.conv .arrayDecay (.mk (.member (.mk (.var (.local "u")) faTy .lvalue default) 3 0)
    (.mk (.array fsTy (.fixed 2)) {} none) .lvalue default) false false []) (.mk (.pointer fsTy) {} none) .rvalue default) ptrTy) true)
    intTy .lvalue default
/-- `*(int *)(u.a + 1)`. -/
def intOfUa1 : Ast.Expr :=
  .mk (.deref (conv (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.member (.mk (.var (.local "u")) faTy .lvalue default) 3 0)
    (.mk (.array fsTy (.fixed 2)) {} none) .lvalue default) false false []) (.mk (.pointer fsTy) {} none) .rvalue default)
    (idxC 1) 4 false) (.mk (.pointer fsTy) {} none) .rvalue default) ptrTy) true) intTy .lvalue default
def intOfZbS : Ast.Expr :=
  .mk (.deref (conv (.mk (.addrOf (.mk (.member (.mk (.var (.local "u")) zbuTy .lvalue default) 5 0)
    (.mk (.composite 4) {} none) .lvalue default)) (.mk (.pointer (.mk (.composite 4) {} none)) {} none) .rvalue default) ptrTy) true)
    intTy .lvalue default

/-- **An array of structures, decayed, and a structure that starts with a
zero-width bit-field** keep the designation (6.7.2.1p15; a zero-width
bit-field is no member that a pointer points to, 6.7.2.1p12):
`*(int *)u.a` is `u.a[0].x`, `*(int *)(u.a + 1)` is `u.a[1].x`, and
`*(int *)&u.s` is `u.s.x`; none touches `u.v`'s bytes. A copy from
`(union fsu *)u.a` names no object (`addrObjP`: another structure or
union may enclose `u.a[0]` or be inside it). -/
theorem first_member_decay_zero_width :
    ¬ VolTouch (Xfa faTy) (some intOfUa) (SemTestsVolatile.vB 8) 0 4 (fun _ => 255) ∧
      ¬ VolTouch (Xfa faTy) (some intOfUa1) (SemTestsVolatile.vB 8) 4 4 (fun _ => 255) ∧
      ¬ VolTouch (Xfa zbuTy) (some intOfZbS) (SemTestsVolatile.vB 4) 0 4 (fun _ => 255) ∧
      addrObj (conv (.mk (.conv .arrayDecay (.mk (.member (.mk (.var (.local "u")) faTy .lvalue default) 3 0)
        (.mk (.array fsTy (.fixed 2)) {} none) .lvalue default) false false []) (.mk (.pointer fsTy) {} none) .rvalue default)
        (.mk (.pointer fsuTy) {} none)) = none := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `(unsigned int *)&u.i`. -/
def uintOfUi : Ast.Expr := conv addrUi (.mk (.pointer (.mk (.int .uint) {} none)) {} none)

/-- `(unsigned int *)(void *)&u.i`. -/
def uintOfVUi : Ast.Expr :=
  conv (conv addrUi (.mk (.pointer (.mk .void {} none)) {} none)) (.mk (.pointer (.mk (.int .uint) {} none)) {} none)

/-- **A conversion to a pointer to the corresponding unsigned type keeps
the designation** (C17 6.5p7: an object may be accessed through it;
`signPointee`): `*(unsigned int *)&u.i` is `u.i`, and touches none of
`u.v`'s bytes; a copy from `(unsigned int *)&u.i` copies from `u.i`; and
so through `void *` (`*(unsigned int *)(void *)&u.i`). -/
theorem sign_cast_designation :
    ¬ VolTouch XU (some (.mk (.deref uintOfUi true) (.mk (.int .uint) {} none) .lvalue default))
      (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧ addrObj uintOfUi = some ui ∧
    ¬ VolTouch XU (some (.mk (.deref uintOfVUi true) (.mk (.int .uint) {} none) .lvalue default))
      (SemTestsVolatile.vB 16) 0 4 (fun _ => 255) ∧ addrObj uintOfVUi = some ui := by
  refine ⟨fun h => ?_, rfl, fun h => ?_, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `(int *)(volatile int *)&u`. -/
def intOfVintOfU : Ast.Expr :=
  conv (conv (.mk (.addrOf (.mk (.var (.local "u")) fsuTy .lvalue default)) (.mk (.pointer fsuTy) {} none) .rvalue default)
    (.mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none)) ptrTy

/-- **A pointer to a union, converted, designates no member when several
fit** (C17 6.7.2.1p16: it points to each): `(volatile int *)&u` may
point to `u.v` or to `u.s.x`, so `*(int *)(volatile int *)&u`, which
casts `volatile` away, is judged by the block's bits, and touches none:
each bit is also `u.s.x`'s, which is not volatile (`Block.VolatileAt`;
defined by C17 6.7.3p6, whose object is the one the lvalue designates,
not the union's). -/
theorem union_cast_ambiguous_not_touch :
    ¬ VolTouch Xfs (some (.mk (.deref intOfVintOfU true) intTy .lvalue default)) (cB Xfs 4 fsuTy) 0 4 (fun _ => 255) :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- **So it is the block's bits that judge it, not a member**: when the
block's declared type (another unit's definition of `u`) is `volatile
int`, the same access touches its volatile bits, though `u.s.x`, a
member it could have been taken to designate, is not volatile. -/
theorem union_cast_ambiguous_bits :
    VolTouch Xfs (some (.mk (.deref intOfVintOfU true) intTy .lvalue default))
      (SemTestsVolatile.uBT 4 (SemTests.fixTy SemTestsVolatile.vintTy)) 0 4 (fun _ => 255) :=
  Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)

/-- `u` and `(int *)&u`. -/
def varFsu : Ast.Expr := .mk (.var (.local "u")) fsuTy .lvalue default
def intOfU : Ast.Expr := conv (.mk (.addrOf varFsu) (.mk (.pointer fsuTy) {} none) .rvalue default) ptrTy

/-- **A `memcpy` operand converted from `&u` names the whole union**
(`addrObjP`, which has no composite table to pick a member), so
`__builtin_memcpy((int *)&u, &j, 4)` is judged by `u`'s volatile parts,
`u.v`'s bytes, and the block's bits there, and touches none: each bit
is also `u.s.x`'s, which is not volatile (`Block.VolatileAt`). -/
theorem memcpy_union_cast_whole :
    addrObj intOfU = some varFsu ∧ ¬ VolTouch Xfs (some varFsu) (cB Xfs 4 fsuTy) 0 4 (fun _ => 255) := by
  refine ⟨rfl, fun h => ?_⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **So does one to a volatile initial member**: `((struct fs *)&o)->x`
and `*(struct fs *)&o` for `struct fo o`, whose `s` is volatile, are in
`o.s` (6.7.2.1p15), and touch it through a non-volatile lvalue
(6.7.3p6), by designation, whatever the block's bytes. -/
theorem first_member_volatile :
    VolTouch Xfo (some (.mk (.member (.mk (.deref fsOfO true) fsTy .lvalue default) 0 0) intTy .lvalue default))
      (cB Xfo 4 foTy) 0 4 (fun _ => 255) ∧
    VolTouch Xfo (some (.mk (.deref fsOfO true) fsTy .lvalue default)) (cB Xfo 4 foTy) 0 4 (fun _ => 255) :=
  ⟨Or.inl ⟨rfl, 0, 0, by decide, by decide, by decide⟩, Or.inl ⟨rfl, 0, 0, by decide, by decide, by decide⟩⟩

/-- `(int *)((unsigned char *)&u.i + 1 - 1)`. -/
def ctripArith : Ast.Expr :=
  conv (.mk (.ptrAdd (.mk (.ptrAdd (conv addrUi ucPtrTy) (idxC 1) 1 false) ucPtrTy .rvalue default) (idxC 1) 1 true)
    ucPtrTy .rvalue default) ptrTy

/-- **Other arithmetic at the character pointer is judged by the
block's bits**: the designation follows only conversions, `&*` and
`+ 0`, so `*(int *)((unsigned char *)&u.i + 1 - 1)` is judged by the
bits of the bytes `u.v` shares with `u.i`, and touches none: each is
also `u.i`'s, which is not volatile (`Block.VolatileAt`). -/
theorem char_trip_arith_not_touch :
    ¬ VolTouch XU (some (.mk (.deref ctripArith true) intTy .lvalue default)) (cB XU 16 SemTestsVolatile.uTy) 0 4 (fun _ => 255) :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-! ### Compatible array types -/

def int2Ty : QualType := .mk (.array intTy (.fixed 2)) {} none
def intUTy : QualType := .mk (.array intTy .incomplete) {} none

/-- `uw.a`, for `union { int a[2]; volatile int v[2]; } uw`. -/
def uwa : Ast.Expr :=
  SemTestsVolatile.mem' (SemTestsVolatile.varU "uw" (.mk (.composite 6) {} none)) 6 0 int2Ty

/-- `(int (*)[])&uw.a`. -/
def uwaCast : Ast.Expr := conv (.mk (.addrOf uwa) (.mk (.pointer int2Ty) {} none) .rvalue default) (.mk (.pointer intUTy) {} none)

/-- **A conversion between pointers to compatible array types keeps the
designation** (`int [2]` and `int []`, C17 6.7.6.2p6; `samePointee`):
a copy from `(int (*)[])&uw.a` copies `uw.a` (`addrObj`), whose bytes,
though `uw.v`'s too, hold no volatile object of `uw.a`. -/
theorem array_compat_designation : samePointee (.mk (.pointer int2Ty) {} none) (.mk (.pointer intUTy) {} none) = true ∧
    addrObj uwaCast = some uwa ∧ ¬ VolTouch XU (some uwa) (cB XU 16 SemTestsVolatile.uwQT) 0 8 (fun _ => 255) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

def cint2Ty : QualType := .mk (.array cintTy (.fixed 2)) {} none

/-- `(const int (*)[2])&uw.a`. -/
def uwaCCast : Ast.Expr :=
  conv (.mk (.addrOf uwa) (.mk (.pointer int2Ty) {} none) .rvalue default) (.mk (.pointer cint2Ty) {} none)

/-- **So does one that qualifies the elements**: an array type's
qualification is its elements' (C17 6.7.3p9), so `(const int (*)[2])&uw.a`
points to `uw.a` too (`sameObjTy`, `arrUnqual`), while a pointer element
keeps its pointee's qualifiers. -/
theorem array_qual_designation :
    samePointee (.mk (.pointer int2Ty) {} none) (.mk (.pointer cint2Ty) {} none) = true ∧
    addrObj uwaCCast = some uwa ∧
    sameObjTy (.array (.mk (.pointer intTy) {} none) (.fixed 2)) (.array (.mk (.pointer cintTy) {} none) (.fixed 2)) = false :=
  ⟨rfl, rfl, rfl⟩

/-! ### A member of an enumerated type -/

def enumE : EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }

def eTy : QualType := .mk (.enum 0) {} none
def vlongTy : QualType := .mk (.int .long) { volatile := true } none

/-- `union { enum E e; volatile long v; enum E ea[2]; enum E a2[2][2]; }`. -/
def uevComp : Composite :=
  { tag := none, isUnion := true, size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "e", type := eTy, offset := 0, align := 4 },
      { name := some "v", type := vlongTy, offset := 0, align := 8 },
      { name := some "ea", type := .mk (.array eTy (.fixed 2)) {} none, offset := 0, align := 4 },
      { name := some "a2", type := .mk (.array (.mk (.array eTy (.fixed 2)) {} none) (.fixed 2)) {} none, offset := 0,
        align := 4 }] }

def uevTy : QualType := .mk (.composite 0) {} none

def unitE : Program where
  target := "x86_64-linux"
  composites := #[uevComp]
  enums := #[enumE]
  strings := #[]
  globals := #[]
  functions := #[]

def XE : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitE] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "u" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "u", type := uevTy, align := 8, loc := default }] } }⟩

/-- `(unsigned char *)&u.e`. -/
def ucOfE : Ast.Expr :=
  conv (.mk (.addrOf (.mk (.member (.mk (.var (.local "u")) uevTy .lvalue default) 0 0) eTy .lvalue default))
    (.mk (.pointer eTy) {} none) .rvalue default) ucPtrTy

/-- `(unsigned char *)&u.ea[1]`. -/
def ucOfEa1 : Ast.Expr :=
  let ea : Ast.Expr := .mk (.member (.mk (.var (.local "u")) uevTy .lvalue default) 0 2) (.mk (.array eTy (.fixed 2)) {} none)
    .lvalue default
  let dec : Ast.Expr := .mk (.conv .arrayDecay ea false false []) (.mk (.pointer eTy) {} none) .rvalue default
  conv (.mk (.addrOf (.mk (.deref (.mk (.ptrAdd dec (idxC 1) 4 false) (.mk (.pointer eTy) {} none) .rvalue default) true)
    eTy .lvalue default)) (.mk (.pointer eTy) {} none) .rvalue default) ucPtrTy

def eRowTy : QualType := .mk (.array eTy (.fixed 2)) {} none

/-- `(unsigned char *)&u.a2[1][0]`. -/
def ucOfA210 : Ast.Expr :=
  let a2 : Ast.Expr := .mk (.member (.mk (.var (.local "u")) uevTy .lvalue default) 0 3)
    (.mk (.array eRowTy (.fixed 2)) {} none) .lvalue default
  let row : Ast.Expr := .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay a2 false false []) (.mk (.pointer eRowTy) {} none)
    .rvalue default) (idxC 1) 8 false) (.mk (.pointer eRowTy) {} none) .rvalue default) true) eRowTy .lvalue default
  let el : Ast.Expr := .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay row false false []) (.mk (.pointer eTy) {} none)
    .rvalue default) (idxC 0) 4 false) (.mk (.pointer eTy) {} none) .rvalue default) true) eTy .lvalue default
  conv (.mk (.addrOf el) (.mk (.pointer eTy) {} none) .rvalue default) ucPtrTy

theorem enum_member_designation :
    ¬ VolTouch XE (some (.mk (.deref ucOfE true) ucharTy .lvalue default)) (SemTestsVolatile.vB 8) 0 1 (fun _ => 255) ∧
      ¬ VolTouch XE (some (.mk (.deref ucOfEa1 true) ucharTy .lvalue default)) (SemTestsVolatile.vB 8) 4 1 (fun _ => 255) ∧
      ¬ VolTouch XE (some (.mk (.deref ucOfA210 true) ucharTy .lvalue default)) (SemTestsVolatile.vB 16) 8 1 (fun _ => 255) ∧
      ¬ VolTouch XE (some (.mk (.deref (.mk (.ptrAdd ucOfE (idxC 5) 1 false) ucPtrTy .rvalue default) true) ucharTy
        .lvalue default)) (cB XE 8 uevTy) 5 1 (fun _ => 255) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, Block.not_volBits_of_noVolBitsB (by decide +kernel)⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `union { volatile enum E x; unsigned char b[16]; }`. -/
def uveComp : Composite :=
  { tag := none, isUnion := true, size := 16, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "x", type := .mk (.enum 0) { volatile := true } none, offset := 0, align := 4 },
      { name := some "b", type := .mk (.array ucharTy (.fixed 16)) {} none, offset := 0, align := 1 }] }

/-- `enum E { A }`, compatible with `unsigned int`. -/
def uveEs : Array EnumInfo :=
  #[{ tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }]

/-- **A volatile member of an enumerated type the table does not size
takes a union's every byte** (a conservative range for an unsized test
fixture; here the table is empty): the range contains byte 12. With a
complete entry compatible with `unsigned int` the member is sized at
its own four bytes (C17 6.7.2.2p4), and the range does not. The intake
refuses the member (`union-volatile-enum-member.c`). -/
theorem volRanges_union_enum : volRanges T #[uveComp] #[] 16 (.mk (.composite 0) {} none) = [(0, 16)] ∧
    volRanges T #[uveComp] uveEs 16 (.mk (.composite 0) {} none) = [(0, 4)] := by decide

/-- `*(unsigned int *)&u.e`. -/
def uintOfE : Ast.Expr :=
  .mk (.deref (conv (.mk (.addrOf (.mk (.member (.mk (.var (.local "u")) uevTy .lvalue default) 0 0) eTy .lvalue default))
    (.mk (.pointer eTy) {} none) .rvalue default) (.mk (.pointer (.mk (.int .uint) {} none)) {} none)) true) (.mk (.int .uint) {} none) .lvalue default

/-- **A conversion to a pointer to the enumerated type's compatible type
is judged by the block's bits** (`enum E` is compatible with `unsigned
int` here, 6.7.2.2p4, so `*(unsigned int *)&u.e` may read `u.e`, 6.5p7,
but `sameObjTy` keeps the types apart): it touches none, since each bit
of `u.v`'s it meets is also `u.e`'s, which is not volatile
(`Block.VolatileAt`). The intake refuses enumerated members
(`Slice.memberOk`). -/
theorem enum_compat_cast_not_touch : ¬ VolTouch XE (some uintOfE) (cB XE 8 uevTy) 0 4 (fun _ => 255) :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- `XE` with `u` declared `volatile`. -/
def XEv : Ctx :=
  ⟨XE.L, { XE.act with body := { XE.act.body with
    locals := #[{ name := "u", type := .mk (.composite 0) { volatile := true } none, align := 8, loc := default }] } }⟩

/-- **The conversion does not designate the enclosing union**: with `u`
declared `volatile` but its block of the plain union's type (another
unit's definition), `*(unsigned int *)&u.e` is still judged by the
block's bits, and touches none; designating `u` would make it touch
`u`, declared `volatile`. -/
theorem enum_compat_cast_volatile_parent : ¬ VolTouch XEv (some uintOfE) (cB XE 8 uevTy) 0 4 (fun _ => 255) :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-! ### `asm` register outputs -/

/-- `x` (block 0, at 16) with its four bytes volatile. -/
def vxMem : Mem :=
  { blocks := fun b => if b = 0 then some (SemTestsAsm.blkAt 16 (SemTestsAsm.intBytes 7) (ty := SemTests.fixTy (SemTests.fxQ .int { volatile := true })))
      else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def rwInfo : AsmInfo := SemTestsAsm.mkInfo #[SemTestsAsm.oR .readWrite] #[]

theorem vx_resolve : vxMem.Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (by decide) (SemTestsAsm.aligned rfl rfl (by decide))

theorem vx_placed : vxMem.AllPlaced := by
  intro b blk hb
  rcases b with _ | b <;> simp [vxMem] at hb; subst hb; rfl

/-- **`asm ("" : "=r"(*(int *)&x))` with `x` defined `volatile`** is
undefined when its output is stored (`Step.asmRetVolUB`), not before: the
block starts, a return, which stores to `x` through an `int` lvalue, is
undefined, and a trap, which stores nothing, is not. -/
theorem asm_vol_out_ub (log : List Event) (k : Cont) (a : Act) :
    (∃ m', Step SemTestsAsm.L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp SemTestsAsm.outInfo
        #[SemTestsAsm.lv SemTestsAsm.intTy] #[] [none] 0) k a [] vxMem) (some (.asm SemTestsAsm.outInfo [none]))
        (.wait [.asm SemTestsAsm.outInfo [none] [] [] [(.blk 0 0 .whole, SemTestsAsm.intTy)] k a] m')) ∧
    Step SemTestsAsm.L .any log (.wait [.asm SemTestsAsm.outInfo [none] [] [] [(.blk 0 0 .whole, SemTestsAsm.intTy)] k a] vxMem)
      (some (.asmRet [.mk 32 1] [] none)) .wrong ∧
    Step SemTestsAsm.L .any log (.wait [.asm SemTestsAsm.outInfo [none] [] [] [(.blk 0 0 .whole, SemTestsAsm.intTy)] k a] vxMem)
      none .trapped :=
  ⟨⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) rfl rfl SemTestsAsm.outInfo_ok .refl vx_placed
    (.outW (b := 0) (off := 0) rfl rfl rfl rfl rfl vx_resolve .nil)
    (SemTestsAsm.nc_reads (by simp [asmFootprints, asmItems, SemTestsAsm.outInfo, SemTestsAsm.mkInfo, RExpr.touched]))
    (SemTestsAsm.disj_single _)
    (SemTestsAsm.share_none (by simp [asmMemory, SemTestsAsm.outInfo, SemTestsAsm.mkInfo])) trivial⟩,
   .asmRetVolUB trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil) (List.mem_singleton_self _) rfl vx_resolve
    rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel)),
   .asmTrap trivial⟩

/-- The register outputs of a block with one operand do not overlap. -/
theorem asm_single_disjoint {m : Mem} {items : List AsmItem} (h : items.length = 1) : AsmOutsDisjoint T #[] m items := by
  intro i j it jt _ _ _ _ _ _ _ _ _ _ _ _ hij hi hj
  have hi' := (List.getElem?_eq_some_iff.1 hi).1
  have hj' := (List.getElem?_eq_some_iff.1 hj).1
  omega

/-- **`"=r"` is not undefined before the block**: no rule makes the
entry of `asm ("" : "=r"(*(int *)&x))`, `x` defined `volatile`, undefined
(the block can start, `asm_vol_out_ub`; `Step.asmVolUB` is for a
read-write output). -/
theorem asm_vol_out_entry_not_ub (log : List Event) (k : Cont) (a : Act) :
    ¬ Step SemTestsAsm.L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp SemTestsAsm.outInfo
      #[SemTestsAsm.lv SemTestsAsm.intTy] #[] [none] 0) k a [] vxMem) none .wrong := by
  have hrs : ∀ {rs : List RExpr}, [none].set 0 (some (RExpr.loc (.blk 0 0 .whole) [])) = rs.map some →
      rs = [.loc (.blk 0 0 .whole) []] := by
    intro rs hh; rcases rs with _ | ⟨_, _ | _⟩ <;> simp at hh; subst hh; rfl
  intro h
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ⟨_, .refl, vx_placed⟩
  | asmVolUB _ hr _ hit _ hrw =>
    obtain rfl := hrs hr
    have hm := List.mem_of_getElem? hit
    simp [asmItems, SemTestsAsm.outInfo, SemTestsAsm.mkInfo, SemTestsAsm.oR] at hm
    subst hm; exact absurd hrw (by decide)
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;>
      simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB hj => have := List.mem_of_getElem? hj; simp at this
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | asmUB _ hr _ hrm hpl _ hn =>
    obtain rfl := hrs hr
    have hb0 := SemTestsAsm.revealMore_keep hrm (b := 0) rfl rfl
    exact hn ⟨_, _, _, _, _, _, _, _, _,
      .outW (b := 0) (off := 0) rfl rfl rfl rfl rfl (.blk hb0 rfl rfl (by decide) (SemTestsAsm.aligned hb0 rfl (by decide)))
        .nil,
      SemTestsAsm.nc_reads (by simp [asmFootprints, asmItems, SemTestsAsm.outInfo, SemTestsAsm.mkInfo, RExpr.touched]),
      SemTestsAsm.share_none (by simp [asmMemory, SemTestsAsm.outInfo, SemTestsAsm.mkInfo]), trivial⟩

theorem rwInfo_ok :
    AsmItemsOK T #[] #[] (asmItems rwInfo #[SemTestsAsm.lv SemTestsAsm.intTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro it hit
  simp [asmItems, rwInfo, SemTestsAsm.mkInfo, SemTestsAsm.oR] at hit
  subst hit
  exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩

/-- **`"+r"` is undefined before the block**, which reads `x` first
(`Step.asmVolUB`). -/
theorem asm_vol_rw_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step SemTestsAsm.L .any log (.expr (.loc (.blk 0 0 .whole) [])
      (.asmOp rwInfo #[SemTestsAsm.lv SemTestsAsm.intTy] #[] [none] 0) k a stk vxMem) none .wrong :=
  .asmVolUB (j := 0) (rs := [.loc (.blk 0 0 .whole) []]) rfl rfl rfl rfl (by vdecide) rfl rfl rfl rfl vx_resolve rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (asm_single_disjoint (by simp [asmItems, rwInfo, SemTestsAsm.mkInfo])) rwInfo_ok .refl vx_placed

/-- `asm ("" : "+r"(*(int *)&x), "=r"(*(int *)&x))`. -/
def ovVInfo : AsmInfo := SemTestsAsm.mkInfo #[SemTestsAsm.oR .readWrite, SemTestsAsm.oR .write] #[]

/-- **Overlapping register outputs stay a refusal on a volatile object**:
with both evaluated, the read-write output of the volatile `x` beside
another output of `x` makes the block neither start nor undefined
(`Step.asmVolUB` asks `AsmOutsDisjoint`, as `asmUB` does). -/
theorem asm_vol_overlap_not_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ Step SemTestsAsm.L .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp ovVInfo
      #[SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsAsm.intTy] #[]
      [some (.loc (.blk 0 0 .whole) []), none] 1) k a stk vxMem) none .wrong := by
  have hrs2 : ∀ {rs : List RExpr}, [some (RExpr.loc (.blk 0 0 .whole) []), none].set 1 (some (.loc (.blk 0 0 .whole) [])) =
      rs.map some → rs = [.loc (.blk 0 0 .whole) [], .loc (.blk 0 0 .whole) []] := by
    intro rs hh; rcases rs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hh
    obtain ⟨rfl, rfl⟩ := hh; rfl
  have hov : ∀ {m₀ : Mem}, m₀.blocks 0 = vxMem.blocks 0 →
      ¬ AsmOutsDisjoint T #[] m₀ (asmItems ovVInfo #[SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsAsm.intTy] #[]
        [.loc (.blk 0 0 .whole) [], .loc (.blk 0 0 .whole) []]) := by
    intro m₀ hb0 hd
    have hr0 : Mem.Resolve m₀ (.blk 0 0 .whole) 4 4 0 0 := .blk hb0 rfl rfl (by decide) (SemTestsAsm.aligned hb0 rfl (by decide))
    have := hd 0 1 _ _ (.blk 0 0 .whole) [] (.blk 0 0 .whole) [] _ _ _ _ 0 0 0 0 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hr0 hr0
    simp [Chunk.size] at this; exact absurd this (by decide)
  intro h
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ⟨_, .refl, vx_placed⟩
  | asmVolUB _ hr _ _ _ _ _ _ _ _ _ _ hd _ hrm =>
    obtain rfl := hrs2 hr; exact hov (SemTestsAsm.revealMore_keep hrm (b := 0) rfl rfl) hd
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;>
      simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB _ hc => obtain ⟨_, hx, -⟩ := hc; simp [RExpr.touched] at hx
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | asmUB _ hr _ hrm _ hdis _ =>
    obtain rfl := hrs2 hr
    exact hov (SemTestsAsm.revealMore_keep hrm (b := 0) rfl rfl) hdis

/-- `SemTestsDeep.mFullR` with a 4-byte, 1-aligned object, not revealed,
as block 1, a `char[4]`. -/
def dupBlk : Block := { SemTestsDeep.oneBlk with size := 4, ty := SemTestsDeep.LDeep.declTy 0 (SemTestsDeep.dBytes 4) }
def dupMem : Mem :=
  { blocks := fun b => if b = 0 then some SemTestsDeep.fullBlk else if b = 1 then some dupBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- Every `Mem.RevealMore` from `dupMem` is `dupMem`. -/
theorem revealMore_dup {m₀ : Mem} : Mem.RevealMore dupMem m₀ → m₀ = dupMem := by
  suffices ∀ m m₀, Mem.RevealMore m m₀ → m = dupMem → m₀ = dupMem from fun h => this _ _ h rfl
  intro m m₀ h
  induction h with
  | refl => exact id
  | @step _ _ _ b _ hr _ ih =>
    intro he; subst he; apply ih
    cases hr with
    | known => rfl
    | fresh hb _ hn hv =>
      rcases b with _ | _ | b
      · simp [dupMem] at hb; subst hb; cases hn
      · simp [dupMem] at hb; subst hb
        obtain ⟨-, h0, h1, hd, -⟩ := hv
        have := hd 0 SemTestsDeep.fullBlk 1 (by decide) rfl rfl trivial
        simp [SemTestsDeep.fullBlk, dupBlk, SemTestsDeep.oneBlk, Mem.addrBound] at h1 this
        omega
      · simp [dupMem] at hb
  | dead hr _ ih =>
    intro he; subst he; apply ih
    cases hr with
    | @fresh b _ _ _ _ hb hal _ _ =>
      rcases b with _ | _ | b <;> simp [dupMem] at hb <;> subst hb <;>
        simp [SemTestsDeep.fullBlk, dupBlk, SemTestsDeep.oneBlk] at hal
    | _ => rfl

theorem dup_not_placed : ¬ ∃ m₀, Mem.RevealMore dupMem m₀ ∧ m₀.AllPlaced := by
  rintro ⟨m₀, hr, hp⟩
  rw [revealMore_dup hr] at hp
  have := hp 1 dupBlk rfl
  simp [dupBlk, SemTestsDeep.oneBlk] at this

/-- See `asm_place_overlap_not_ub`. -/
def dupInfo : AsmInfo := SemTestsAsm.mkInfo #[SemTestsAsm.oR .write, SemTestsAsm.oR .write] #[]
def dupOuts : Array Ast.Expr := #[SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsAsm.intTy]

/-- **No silent step to `.wrong` for overlapping register outputs in
`dupMem`** (see `Step.asmPlaceUB` and `AsmOutsApart`; mutant
`rf-asmplace-apart`). -/
theorem asm_place_overlap_not_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ Step SemTestsAsm.L .any log
      (.expr (.loc (.blk 1 0 .whole) []) (.asmOp dupInfo dupOuts #[] [some (.loc (.blk 1 0 .whole) []), none] 1) k a stk dupMem)
      none .wrong := by
  have hrs : ∀ {rs : List RExpr}, [some (RExpr.loc (.blk 1 0 .whole) []), none].set 1 (some (.loc (.blk 1 0 .whole) [])) =
      rs.map some → rs = [.loc (.blk 1 0 .whole) [], .loc (.blk 1 0 .whole) []] := by
    intro rs hh; rcases rs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hh
    obtain ⟨rfl, rfl⟩ := hh; rfl
  have hres : dupMem.Resolve (.blk 1 0 .whole) 4 1 1 0 := .blk rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _
  intro h
  cases h with
  | asmPlaceUB _ hr _ hd _ =>
    obtain rfl := hrs hr
    have := hd 0 1 _ _ (.blk 1 0 .whole) [] (.blk 1 0 .whole) [] _ _ _ _ 1 0 1 0 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hres
      (hres)
    simp [Chunk.size] at this; exact absurd this (by decide)
  | asmUB _ _ _ hrm hpl => exact dup_not_placed ⟨_, hrm, hpl⟩
  | asmVolUB _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrm hpl => exact dup_not_placed ⟨_, hrm, hpl⟩
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;>
      simp [RedInSlice, NullptrRedex, accessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB _ hc => obtain ⟨_, hx, -⟩ := hc; simp [RExpr.touched] at hx
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp

/-- `vxMem` with an unplaced 8-byte, 2-aligned buffer as block 1. -/
def bufBlk : Block := SemTests.blk0 (SemTests.fixTy (SemTests.fxArr (SemTests.fxQ .short) 4)) 8 2 (.object true) .unit none false
def ovpMem : Mem :=
  { blocks := fun b => if b = 0 then vxMem.blocks 0 else if b = 1 then some bufBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `buf` can be placed at 32, beside `x` at 16, so every block of
`ovpMem` can be (see `Step.asmPlaceUB`). -/
theorem ovp_reveal : ∃ m₀, Mem.RevealMore ovpMem m₀ ∧ m₀.AllPlaced := by
  have hc : Mem.Consistent ovpMem (fun b => if b = 0 then 16 else 32) := by
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [ovpMem] at hc⟩
    · rcases b with _ | _ | b <;> simp [ovpMem, vxMem, bufBlk, SemTests.blk0] at hb <;> subst hb <;>
        simp [SemTestsAsm.blkAt, Block.Fits, Mem.addrBound]
    · rcases b with _ | _ | b <;> rcases b' with _ | _ | b' <;>
        simp [ovpMem, vxMem, bufBlk, SemTests.blk0] at hb hb' hne <;> subst hb hb' <;> simp [SemTestsAsm.blkAt]
  refine ⟨_, .step (.fresh (b := 1) (blk := bufBlk) (a := 32) rfl rfl rfl
    ⟨by decide, by decide, by simp [bufBlk, SemTests.blk0, Mem.addrBound], fun b' blk' a' hne hb' ha' _ => ?_,
      _, Mem.placement_of_bounded hc (fun b blk hb => by
        rcases b with _ | _ | b <;> simp [ovpMem, vxMem, bufBlk, SemTests.blk0] at hb <;> subst hb <;>
          simp [SemTestsAsm.blkAt, Mem.addrBound]), rfl⟩) .refl, ?_⟩
  · rcases b' with _ | _ | b' <;> simp [ovpMem, vxMem] at hb' hne
    subst hb'; simp [SemTestsAsm.blkAt] at ha'; subst ha'; simp [bufBlk, SemTests.blk0, SemTestsAsm.blkAt]
  · intro b blk hb
    rcases b with _ | _ | b <;> simp [Mem.update, ovpMem, vxMem] at hb <;> subst hb <;> rfl

/-- `asm ("" : "+r"(*(int *)&x), "=r"(*(int *)buf), "=r"(*(int *)buf),
"=r"(*(int *)(buf + 2)), "=r"(*(int *)(buf + 2)))`. -/
def ovpInfo : AsmInfo := SemTestsAsm.mkInfo
  #[SemTestsAsm.oR .readWrite, SemTestsAsm.oR .write, SemTestsAsm.oR .write, SemTestsAsm.oR .write,
    SemTestsAsm.oR .write] #[]
def ovpOuts : Array Ast.Expr := #[SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsAsm.intTy,
  SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsAsm.intTy]
def ovpRs : List RExpr :=
  [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .loc (.blk 1 0 .whole) [], .loc (.blk 1 2 .whole) [], .loc (.blk 1 2 .whole) []]

/-- The operands evaluated before the last. -/
def ovpRes : List (Option RExpr) :=
  [some (.loc (.blk 0 0 .whole) []), some (.loc (.blk 1 0 .whole) []), some (.loc (.blk 1 0 .whole) []), some (.loc (.blk 1 2 .whole) []), none]

/-- Revealing addresses keeps every block but for its address. -/
theorem revealMore_fields {m m₁ : Mem} (h : Mem.RevealMore m m₁) :
    ∀ {b blk}, m.blocks b = some blk → ∃ blk', m₁.blocks b = some blk' ∧ { blk' with addr := blk.addr } = blk := by
  induction h with
  | refl => exact fun hb => ⟨_, hb, rfl⟩
  | @step _ _ _ b' _ hr _ ih =>
    intro b blk hb
    cases hr with
    | known => exact ih hb
    | fresh hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        obtain ⟨blk', h1, h2⟩ := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact ⟨blk', h1, by simpa using congrArg (fun x : Block => { x with addr := blk.addr }) h2⟩
      · exact ih (by simp [Mem.update, hbb, hb])
  | dead hr _ ih =>
    intro b blk hb
    cases hr with
    | @fresh b' _ _ _ _ hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        obtain ⟨blk', h1, h2⟩ := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact ⟨blk', h1, by simpa using congrArg (fun x : Block => { x with addr := blk.addr }) h2⟩
      · exact ih (by simp [Mem.update, hbb, hb])
    | _ => exact ih hb

/-- In every complete placement one pair of the buffer's outputs
resolves, and its two outputs overlap: at offset 0 where the buffer's
address is a multiple of 4, at offset 2 otherwise. -/
theorem ovp_overlap {m₀ : Mem} (hrm : Mem.RevealMore ovpMem m₀) (hpl : m₀.AllPlaced) :
    ¬ AsmOutsDisjoint T #[] m₀ (asmItems ovpInfo ovpOuts #[] ovpRs) := by
  intro hd
  obtain ⟨blk, hb1, heq⟩ := revealMore_fields hrm (b := 1) (blk := bufBlk) rfl
  have hal : blk.align = 2 := congrArg Block.align heq
  have hsz : blk.size = 8 := congrArg Block.size heq
  have hlive : blk.alive = true := congrArg Block.alive heq
  have hk : blk.kind = .object true := congrArg Block.kind heq
  have hobj : blk.isObject = true := by simp [Block.isObject, hk]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hpl 1 blk hb1)
  have hres : ∀ off, (∀ pl, m₀.Consistent pl → (a + off) % 4 = 0) → off + 4 ≤ 8 →
      m₀.Resolve (.blk 1 off .whole) 4 4 1 off := fun off h hle =>
    .blk hb1 hlive hobj (by omega) (fun pl hc => by
      simp only [Mem.locOf, Ptr.loc, SemTestsAsm.placed hb1 ha hc.1]; exact h pl hc.1)
  have hpar : ∀ pl, m₀.Consistent pl → a % 2 = 0 := fun pl hc => by
    have := (hc.1 1 blk hb1).1; rw [SemTestsAsm.placed hb1 ha hc, hal] at this; exact this
  by_cases h4 : a % 4 = 0
  · have hr := hres 0 (fun _ _ => by omega) (by decide)
    have := hd 1 2 _ _ (.blk 1 0 .whole) [] (.blk 1 0 .whole) [] _ _ _ _ 1 0 1 0 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hr hr
    simp [Chunk.size] at this; exact absurd this (by decide)
  · have hr := hres 2 (fun pl hc => by have := hpar pl hc; omega) (by decide)
    have := hd 3 4 _ _ (.blk 1 2 .whole) [] (.blk 1 2 .whole) [] _ _ _ _ 1 2 1 2 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hr hr
    simp [Chunk.size] at this; exact absurd this (by decide)

/-- **Overlap is judged in the execution's placement** (`Step.asmVolUB`,
`Mem.RevealMore`, `Mem.AllPlaced`, as `asmUB`): with every operand
evaluated, the read-write output of the volatile `x` beside two pairs of
outputs of an unplaced, 2-aligned buffer, at offsets 0 and 2, makes the
block neither start nor undefined. Before the placement neither pair
resolves (each is aligned to 4 in some placements only), but in every
complete one a pair resolves and overlaps (`ovp_overlap`). -/
theorem asm_vol_overlap_placed_not_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ Step SemTestsAsm.L .any log (.expr (.loc (.blk 1 2 .whole) []) (.asmOp ovpInfo ovpOuts #[] ovpRes 4) k a stk ovpMem)
      none .wrong := by
  have hrs : ∀ {rs : List RExpr}, ovpRes.set 4 (some (.loc (.blk 1 2 .whole) [])) = rs.map some → rs = ovpRs := by
    intro rs hh
    rcases rs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> simp [ovpRes] at hh
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh; rfl
  intro h
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ovp_reveal
  | asmVolUB _ hr _ _ _ _ _ _ _ _ _ _ hd _ hrm hpl =>
    obtain rfl := hrs hr; exact ovp_overlap hrm hpl hd
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;>
      simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB _ hc => obtain ⟨_, hx, -⟩ := hc; simp [RExpr.touched] at hx
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | asmUB _ hr _ hrm hpl hdis _ =>
    obtain rfl := hrs hr; exact ovp_overlap hrm hpl hdis

/-- `asm ("" : "+r"(*(int *)&x), "=r"(w))` with `w` a `volatile int`
(block 1). -/
def mixVInfo : AsmInfo := SemTestsAsm.mkInfo #[SemTestsAsm.oR .readWrite, SemTestsAsm.oR .write] #[]

/-- Its operands have no meaning: a register output of a volatile
object (`AsmItemsOK`). -/
theorem mixV_not_ok :
    ¬ AsmItemsOK T #[] #[] (asmItems mixVInfo #[SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsVolatile.vintTy] #[]
      [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) []]) := by
  intro hok
  have := (hok _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).1 (by decide)
  exact absurd this.1 (by decide)

/-- **A block whose operands have no meaning stays a refusal on a
volatile object**: with both operands evaluated, the read-write output
of the volatile `x` beside a register output of the volatile `w` makes
the block neither start nor undefined (`Step.asmVolUB` asks
`AsmItemsOK`, as `asmUB` does). -/
theorem asm_vol_mixed_not_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ Step SemTestsAsm.L .any log (.expr (.loc (.blk 1 0 .whole) []) (.asmOp mixVInfo
      #[SemTestsAsm.lv SemTestsAsm.intTy, SemTestsAsm.lv SemTestsVolatile.vintTy] #[]
      [some (.loc (.blk 0 0 .whole) []), none] 1) k a stk vxMem) none .wrong := by
  have hrs2 : ∀ {rs : List RExpr}, [some (RExpr.loc (.blk 0 0 .whole) []), none].set 1 (some (.loc (.blk 1 0 .whole) [])) =
      rs.map some → rs = [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) []] := by
    intro rs hh; rcases rs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hh
    obtain ⟨rfl, rfl⟩ := hh; rfl
  intro h
  cases h with
  | asmPlaceUB _ _ _ _ hn => exact hn ⟨_, .refl, vx_placed⟩
  | asmVolUB _ hr _ _ _ _ _ _ _ _ _ _ _ hok =>
    obtain rfl := hrs2 hr; exact mixV_not_ok hok
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;>
      simp [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | allocaUB _ hp _ _ _ => cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB _ hc => obtain ⟨_, hx, -⟩ := hc; simp [RExpr.touched] at hx
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | asmUB _ hr hok =>
    obtain rfl := hrs2 hr; exact mixV_not_ok hok

/-! ### Bit-fields -/

def uintTy : QualType := .mk (.int .uint) {} none
def bfF0 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := false }

/-- `struct sb { unsigned f : 3; volatile int v; }`. -/
def sbComp : Composite :=
  { tag := some "sb", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "f", type := uintTy, offset := 0, bitField := some bfF0, align := 4 },
      { name := some "v", type := SemTestsVolatile.vintTy, offset := 4, align := 4 }] }

def sbTy : QualType := .mk (.composite 0) {} none
def sbPtrTy : QualType := .mk (.pointer sbTy) {} none

def unitB : Program where
  target := "x86_64-linux"
  composites := #[sbComp]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def localsB : Array LocalVar :=
  #[{ name := "s", type := sbTy, align := 4, loc := default }, { name := "p", type := sbPtrTy, align := 8, loc := default }]

def XB : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitB] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "s" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := localsB } }⟩

/-- The read of the bit-field `x.f`, `x` at block 0. -/
def bfRead (x : Ast.Expr) : RExpr :=
  .op (.conv .lvalue (.mk (.bitField x 0 0) uintTy .lvalue default) false false []) uintTy
    [.op (.bitField x 0 0) uintTy [.loc (.blk 0 0 .whole) []]]

/-- `*p`, for `struct sb *p`: it names no object. -/
def starP : Ast.Expr :=
  .mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) sbPtrTy .lvalue default) false false []) sbPtrTy .rvalue default)
    false) sbTy .lvalue default

/-- `s`. -/
def varS : Ast.Expr := .mk (.var (.local "s")) sbTy .lvalue default

/-- `volatile struct sb`. -/
def vsbTy : QualType := .mk (.composite 0) { volatile := true } none

/-- Block 0, `s`, of the declared type `t`. -/
def memB (t : QualType) : Mem :=
  { blocks := fun b => if b = 0 then some { blk 8 with ty := XB.L.declTy 0 t } else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem bfAt0 (t : QualType) : BFAt (XB.L.comps XB.act.unit) (memB t) 0 0 (.blk 0 0 .whole) bfF0 0 0 :=
  ⟨_, 8, .uint, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blk]) (aligned0 rfl rfl (by decide))⟩

/-- **A read of `(*p).f` for `p` pointing to a `volatile struct sb`** (all
its bits volatile) is undefined, by the field's bits. -/
theorem bf_vol_read_ub : RedUB XB (bfRead starP) (memB vsbTy) :=
  .volBitField rfl rfl (bfAt0 _) rfl (Block.volBits_of_volAtB 0 0 (by decide) (by decide) (by decide) (by decide +kernel))
    (.load rfl rfl)

/-- `struct s2 { unsigned f : 3; }` and `union ua { volatile struct s2 a;
struct s2 b; }`. -/
def s2Comp : Composite :=
  { tag := some "s2", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
    packed := false, members := #[{ name := some "f", type := uintTy, offset := 0, bitField := some bfF0, align := 4 }] }
def uaComp : Composite :=
  { tag := some "ua", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "a", type := .mk (.composite 0) { volatile := true } none, offset := 0, align := 4 },
      { name := some "b", type := .mk (.composite 0) {} none, offset := 0, align := 4 }] }

def s2PtrTy : QualType := .mk (.pointer sbTy) {} none

def XBU : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitB with composites := #[s2Comp, uaComp] }] },
    { unit := 0, fn := default, va := none, locals := fun _ => none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "p", type := s2PtrTy, align := 8, loc := default }] } }⟩

/-- Block 0, `u`, of `XBU`'s declared type `t`. -/
def memBU (t : QualType) : Mem :=
  { blocks := fun b => if b = 0 then some { blk 4 with ty := XBU.L.declTy 0 t } else none, next := 1, clock := 1,
    retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **A read of `(*p).f` for `struct s2 *p` pointing to `u.a`, of a
`volatile union ua u`**, through the non-volatile bit-field lvalue
(`unsigned`), is undefined: both alternatives' `f` bits are volatile
(`RedUB.volBitField`, by the bits, the designation lost). In a plain
`union ua` each is also `u.b.f`'s, and the read is defined
(`SemTestsVolBits.bf_union_alt_ptr_defined`). -/
theorem bf_union_alt_read_ub : RedUB XBU (bfRead starP) (memBU (.mk (.composite 1) { volatile := true } none)) :=
  .volBitField rfl rfl ⟨_, 4, .uint, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blk]) (aligned0 rfl rfl (by decide))⟩ rfl
    (Block.volBits_of_volAtB 0 0 (by decide) (by decide) (by decide) (by decide +kernel)) (.load rfl rfl)

/-- `s2`'s member `f`. -/
def s2F : Member := { name := some "f", type := uintTy, offset := 0, bitField := some bfF0, align := 4 }

/-- `ua`'s member `b`. -/
def uaB : Member := { name := some "b", type := .mk (.composite 0) {} none, offset := 0, align := 4 }

/-- `memBU`'s one block has its address, so revealing more changes
nothing. -/
theorem memBU_revealMore {t : QualType} {m₁ : Mem} (h : Mem.RevealMore (memBU t) m₁) : m₁ = memBU t := by
  suffices ∀ m, Mem.RevealMore m m₁ → m = memBU t → m₁ = m from this _ h rfl
  clear h
  intro m h
  induction h with
  | refl => exact fun _ => rfl
  | step hr _ ih =>
    intro hm
    subst hm
    cases hr with
    | known => exact ih rfl
    | fresh hb _ hna =>
      simp only [memBU] at hb
      split at hb
      · cases hb; simp [blk] at hna
      · cases hb
  | dead hr _ ih =>
    intro hm
    subst hm
    cases hr with
    | known => exact ih rfl
    | fresh hb hd =>
      simp only [memBU] at hb
      split at hb
      · cases hb; simp [blk] at hd
      · cases hb
    | none => exact ih rfl
    | other => exact ih rfl

/-- `u.b.f`'s bits are not volatile in a plain `union ua`: `(*p).f`
through `struct s2 *p` touches none (`BFTouch`, by the bits). -/
theorem bf_union_alt_not_touch : ¬ BFTouch XBU starP 0 0 { blk 4 with ty := XBU.L.declTy 0 (.mk (.composite 1) {} none) } bfF0 0 := by
  show ¬ VolFacts.Bits _ (0 + bfCoverOff bfF0) (bfCoverLen bfF0) (bfMask bfF0 0)
  rintro ⟨j, k, h1, h2, hm, hv⟩
  have hj : j = 0 := by simp [bfCoverOff, bfCoverLen, bfF0] at h1 h2; omega
  subst hj
  have hk : k < 3 := by
    have hd : ∀ k, k < 8 → (bfMask bfF0 0 0).getLsbD k = true → k < 3 := by decide
    exact hd k (BitVec.lt_of_getLsbD hm) hm
  obtain ⟨-, hv⟩ := hv
  exact VolFacts.not_volatileAt_of_leaf
    (Leaf.bitField (i := 0) (mb := s2F) (Sub.member (i := 1) (mb := uaB) Sub.self rfl rfl rfl) rfl rfl rfl (by omega) (Nat.le_refl _) ⟨rfl, by simp [bfF0], by simp [bfF0]; omega⟩) rfl hv

/-- **In a plain `union ua` the same read is not undefined**: it has a
step (`Red.bfLoad`), and `RedUB.volBitField` finds no volatile bit
(`bf_union_alt_not_touch`), the counterpart of `bf_union_alt_read_ub`. -/
theorem bf_union_alt_read_not_ub : ¬ RedUB XBU (bfRead starP) (memBU (.mk (.composite 1) {} none)) := by
  have hstep : ∃ r' m', Red XBU (bfRead starP) (memBU (.mk (.composite 1) {} none)) r' m' :=
    ⟨_, _, .bfLoad rfl ⟨_, 4, .uint, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blk]) (aligned0 rfl rfl (by decide))⟩
      (by simp [BFClash, WriteClash]) (.mk rfl (.other (fun _ _ h => nomatch h) .nil))⟩
  intro h
  cases h with
  | placed hm _ hn => rw [memBU_revealMore hm] at hn; exact hn hstep
  | bitField hm _ hn => rw [memBU_revealMore hm] at hn; exact hn hstep
  | volBitField ha _ hat hb ht =>
    cases ha
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (XBU.L.comps XBU.act.unit) 0 0 = some s2F := rfl
    rw [e] at hm; cases hm; cases hbf
    simp only [memBU, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    exact bf_union_alt_not_touch ht
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht <;> cases ha
  | _ => simp_all [NullptrRedex, accessed, vaAccessed, bfRead]

def ldQT : QualType := .mk (.float .longDouble) {} none

/-- `(*p).f += 1.0L`: the computation is in `long double`. -/
def bfLd : RExpr :=
  .op (.compoundAssign .add .longDouble (.mk (.bitField starP 0 0) uintTy .lvalue default) (rv ldQT) ldQT .usualArith
      .assign false) uintTy
    [.op (.bitField starP 0 0) uintTy [.loc (.blk 0 0 .whole) []], .val (.int 1) []]

/-- **A bit-field access the semantics does not cover stays a refusal on
a volatile structure**: `(*p).f += 1.0L` computes in `long double`,
outside the slice on the baseline target (`BFRedex`), so
`RedUB.volBitField` does not apply, though its bits are volatile. -/
theorem bf_vol_ld_not_ub : ¬ RedUB XB bfLd (memB vsbTy) := by
  have hnf : ∀ f, fltFmt T .longDouble ≠ some f := fun f h => by cases h
  have hnb : ¬ BFRedex T #[] bfLd := by
    intro hb
    cases hb with
    | compound _ _ _ _ hc => obtain ⟨_, hc⟩ := hc; cases hc
    | fcompound _ _ hf => obtain ⟨-, ⟨fk, f, hfk, hf, -⟩, -⟩ := hf; cases hfk; exact hnf f hf
  intro h
  cases h with
  | placed _ hs => exact absurd (hs.1 _ List.mem_cons_self) (by decide)
  | bitField => exact hnb ‹_›
  | volBitField => exact hnb ‹_›
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht <;> cases ha
  | _ => simp_all [NullptrRedex, accessed, vaAccessed, bfLd, arithFltOf]

/-- **`s.f` beside the volatile member `s.v` touches nothing**: `s` is
named, and the field is not declared `volatile` (`BFTouch`). -/
theorem bf_member_not_touch : ¬ BFTouch XB varS 0 0 (cB XB 8 sbTy) bfF0 0 := by
  intro h
  rcases h with h | h <;> cases h

def vuintTy : QualType := .mk (.int .uint) { volatile := true } none
def bfV3 : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 3, width := 3, «signed» := false }

/-- `struct sb2 { unsigned f : 3; volatile unsigned v : 3; }`: both fields
in byte 0. -/
def sb2Comp : Composite :=
  { tag := some "sb2", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "f", type := uintTy, offset := 0, bitField := some bfF0, align := 4 },
      { name := some "v", type := vuintTy, offset := 0, bitField := some bfV3, align := 4 }] }

def XB2 : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitB with composites := #[sb2Comp] }] }, XB.act⟩

/-- **`s.f` shares its byte with the volatile `s.v`, and touches
nothing**: the access is of the field `f` (`BFTouch`, by designation),
not of the byte; `s.v` is volatile. -/
theorem bf_shared_byte : ¬ BFTouch XB2 varS 0 0 (cB XB2 4 sbTy) bfF0 0 ∧
    BFTouch XB2 varS 0 1 (cB XB2 4 sbTy) bfV3 0 := by
  refine ⟨fun h => ?_, ⟨Or.inr rfl, 0, 3, by decide, by decide, by decide⟩⟩
  rcases h with ⟨h | h, -⟩ <;> cases h

/-- `struct { volatile unsigned : 3; unsigned m : 5; }`: an unnamed
volatile bit-field of width 3 beside `m` in one four-byte unit. -/
def ubfComp : Composite :=
  { tag := none, isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[
      { name := none, type := .mk (.int .uint) { volatile := true } none, offset := 0, align := 4,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, signed := false } },
      { name := some "m", type := uintTy, offset := 0, align := 4,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 3, width := 5, signed := false } }] }

/-- **An unnamed bit-field is padding, not a volatile object** (C17
6.7.2.1p12): it gives no volatile bytes, though its type is volatile, so
neither `m` nor a copy of the structure touches one. -/
theorem volRanges_unnamed_bitfield : volRanges T #[ubfComp] #[] 4 (.mk (.composite 0) {} none) = [] := by decide

/-! ### `va_list` -/

/-- `volatile va_list`: `volatile struct __va_list_tag[1]`. -/
def vapTy : DeclTy :=
  .declared
    { target := T, unit := 0, comps := #[SemTestsVarargs.vaTagComp], enums := #[],
      type := .mk (.array (.mk (.composite 0) { volatile := true } none) (.fixed 1)) {} none }

/-- `volatile va_list ap` (block 0), its 24 bytes volatile. -/
def vapMem : Mem :=
  { blocks := fun b => if b = 0 then some (SemTestsVarargs.blkOf vapTy 24 8 16) else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **`va_start(*(va_list *)&ap, n)` for `volatile va_list ap`** writes
the structure through a non-volatile lvalue, and is undefined
(`RedUB.volVa`, by the bytes: the operand names no object here); so are
a `va_copy` from it, a `va_arg` and a `va_end` on it, and a `va_copy` of
an ordinary list into it. -/
theorem va_vol_ub : RedUB SemTestsVarargs.X (SemTestsVarargs.startR SemTestsVarargs.ap) vapMem ∧
    RedUB SemTestsVarargs.X (SemTestsVarargs.copyR (.blk 1 0 .whole) SemTestsVarargs.ap) vapMem ∧
    RedUB SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.intTy SemTestsVarargs.ap) vapMem ∧
    RedUB SemTestsVarargs.X (SemTestsVarargs.endR SemTestsVarargs.ap) vapMem ∧
    RedUB SemTestsVarargs.X (SemTestsVarargs.copyR SemTestsVarargs.ap (.blk 1 0 .whole)) vapMem := by
  have hr : vapMem.Resolve (vapMem.norm SemTestsVarargs.ap) vaListSize 8 0 0 :=
    SemTestsVarargs.resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  have hv : (SemTestsVarargs.blkOf vapTy 24 8 16).VolBits 0 vaListSize (fun _ => 255) :=
    Block.volBits_255 0 (Nat.le_refl _) (by decide) (by decide +kernel)
  exact ⟨.volVa (a := some SemTestsVarargs.apE) (List.mem_singleton_self _) hr rfl hv (by vinslice),
    .volVa (a := some SemTestsVarargs.apE) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hr rfl hv (by vinslice),
    .volVa (a := some SemTestsVarargs.apE) (List.mem_singleton_self _) hr rfl hv (by vinslice),
    .volVa (a := some SemTestsVarargs.apE) (List.mem_singleton_self _) hr rfl hv (by vinslice),
    .volVa (a := some SemTestsVarargs.apE) List.mem_cons_self hr rfl hv (by vinslice)⟩

/-- **`va_arg(*(va_list *)&ap, double)` is undefined too**: the SSE
class is of the slice (`vaClass`), so `RedUB.volVa` applies. -/
theorem va_vol_double_ub :
    RedUB SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.dTy SemTestsVarargs.ap) vapMem := by
  have hr : vapMem.Resolve (vapMem.norm SemTestsVarargs.ap) vaListSize 8 0 0 :=
    SemTestsVarargs.resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
  have hv : (SemTestsVarargs.blkOf vapTy 24 8 16).VolBits 0 vaListSize (fun _ => 255) :=
    Block.volBits_255 0 (Nat.le_refl _) (by decide) (by decide +kernel)
  exact .volVa (a := some SemTestsVarargs.apE) (List.mem_singleton_self _) hr rfl hv (by vinslice)

/-- **`va_arg(*(va_list *)&ap, long double)` stays a refusal**: the
rules give no layout to a `long double` (`vaClass`), so the node is not
of the slice and `RedUB.volVa`, which asks `RedInSlice`, does not
apply. -/
theorem va_vol_long_double_not_ub :
    ¬ RedUB SemTestsVarargs.X (SemTestsVarargs.argR (.mk (.float .longDouble) {} none) SemTestsVarargs.ap) vapMem := by
  intro h
  cases h with
  | placed _ hs => cases hs.2.2.1
  | volVa _ _ _ _ hs => cases hs.2.2.1
  | volVaArg _ _ _ _ hs => cases hs.2.2.1
  | vaArgBad _ _ _ hs => cases hs.2.2.1
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht <;> cases ha
  | _ => (try cases ‹BFRedex _ _ _›) <;>
    simp_all [NullptrRedex, accessed, SemTestsVarargs.argR]

/-- `static volatile long g`'s type. -/
def vgDeclTy : DeclTy :=
  .declared { target := T, unit := 0, comps := #[], enums := #[], type := .mk (.int .long) { volatile := true } none }

/-- An ordinary `va_list` (block 0) whose structure is `apBytes gp 0`,
with `reg_save_area` and `overflow_arg_area` at the starts of blocks 1
and 2, each a `volatile long`. -/
def vgMem (gp : Nat) : Mem :=
  Mem.setAt
    { blocks := fun b => if b = 0 then some (SemTestsVarargs.blkOf SemTestsVarargs.vaListTy 24 8 16) else
        if b = 1 ∨ b = 2 then some (SemTestsVarargs.blkOf vgDeclTy 8 8 (64 + 16 * b)) else none,
      next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id,
      vaLive := fun _ _ => false }
    0 0 (SemTestsVarargs.apBytes gp 0)

theorem vg_vol (gp b : Nat) (hb : b = 1 ∨ b = 2) :
    ∃ blk, (vgMem gp).blocks b = some blk ∧ VolTouch SemTestsVarargs.X none blk 0 8 (fun _ => 255) := by
  rcases hb with rfl | rfl <;>
    exact ⟨_, rfl, Block.volBits_255 0 (Nat.le_refl _) (by decide) (by decide +kernel)⟩

/-- The argument load of `va_arg(ap, long)` at block `b`'s start, the
bytes being indeterminate. -/
theorem vg_load : (∃ v, (vgMem 0).Load (.int 8 true) 8 (.blk 1 0 .whole) 1 0 (vgMem 0) v) ∧
    ∃ v, (vgMem 48).Load (.int 8 true) 8 (.blk 2 0 .whole) 2 0 (vgMem 48) v :=
  ⟨⟨_, .mk (SemTestsVarargs.resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
      (.indet (by decide) (by decide) (SemTestsVarargs.noFrags _ _ (by decide)) (by decide))⟩,
   ⟨_, .mk (SemTestsVarargs.resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
      (.indet (by decide) (by decide) (SemTestsVarargs.noFrags _ _ (by decide)) (by decide))⟩⟩

/-- **`va_arg` reading a volatile object as its argument is undefined**
(`RedUB.volVaArg`: only bytes written into the list reach it, which C17 gives no meaning), on both paths: from the
register save area, which the list points at `g` (`gp_offset` 0), and
from the overflow area, which it points at another `volatile long`
(`gp_offset` 48, the registers used up). The list itself is an ordinary
object, so `RedUB.volVa` does not apply. -/
theorem va_arg_vol_arg_ub :
    RedUB SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.longTy SemTestsVarargs.ap) (vgMem 0) ∧
    RedUB SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.longTy SemTestsVarargs.ap) (vgMem 48) := by
  constructor
  · obtain ⟨blk, hb, hv⟩ := vg_vol 0 1 (.inl rfl)
    obtain ⟨v, hl⟩ := vg_load.1
    refine .volVaArg .refl (.reg (w := 1) (v := v) rfl rfl
      (SemTestsVarargs.get_ap 0 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (SemTestsVarargs.ptrAdd_of 0 rfl ⟨rfl, rfl⟩ (by decide)) ?_) hb hv (by vinslice)
    rw [SemTestsVarargs.commitAdd_blk]; exact hl
  · obtain ⟨blk, hb, hv⟩ := vg_vol 48 2 (.inr rfl)
    obtain ⟨v, hl⟩ := vg_load.2
    exact .volVaArg .refl (.ovf (w := 1) (v := v) rfl rfl
      (SemTestsVarargs.get_ap 48 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (.blk rfl) rfl (by simp) rfl hl) hb hv (by vinslice)

/-- **`VaArgLoad` is the rules' read** (a guard on its copied premises):
each `va_arg` step (`Red.vaArgReg`, `vaArgOvf`, `vaArgSse`,
`vaArgSseOvf`) makes the read `VaArgLoad` describes, at the same chunk,
block, offset and memory after the load, `m₂`, which the step's result
then stores the moved cursor into, after revealing the overflow area's
address when the cursor goes past its end (`VaOvfNext`). -/
theorem vaArgLoad_of_red {X : Ctx} {ap : Ast.Expr} {ty : QualType} {p : Ptr} {fp m r m'}
    (h : Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m r m') :
    ∃ c bq oq m₂ v, VaArgLoad X m p ty c bq oq m₂ ∧ r = .val v fp ∧
      ∃ m₃ b off bs, (m₃ = m₂ ∨ ∃ bo o np, VaOvfNext m₂ bo o m₃ np) ∧ m' = m₃.setAt b off bs := by
  cases h with
  | vaArgReg h1 h2 h3 h4 h5 h6 => exact ⟨_, _, _, _, _, .reg h1 h2 h3 h4 h5 h6, rfl, _, _, _, _, .inl rfl, rfl⟩
  | vaArgOvf h1 h2 h3 h4 h5 h6 h7 h8 h9 _ _ _ _ _ hn =>
    exact ⟨_, _, _, _, _, .ovf h1 h2 h3 h4 h5 h6 h7 h8 h9, rfl, _, _, _, _, .inr ⟨_, _, _, hn⟩, rfl⟩
  | vaArgSse h1 h2 h3 h4 h5 h6 => exact ⟨_, _, _, _, _, .sse h1 h2 h3 h4 h5 h6, rfl, _, _, _, _, .inl rfl, rfl⟩
  | vaArgSseOvf h1 h2 h3 h4 h5 h6 _ _ _ _ hn =>
    exact ⟨_, _, _, _, _, .sseOvf h1 h2 h3 h4 h5 h6, rfl, _, _, _, _, .inr ⟨_, _, _, hn⟩, rfl⟩
  | @pendLift _ _ _ i _ _ _ _ hk => rcases i with _ | _ <;> cases hk

/-- **`VaArgLoad` chooses the bank as the rules do** (the other direction
of the guard on its copied premises): with `gp_offset` 48 (the registers
used up) an `int`'s read is the overflow area's (block 2), never the
register save area's, so weakening `VaArgLoad.reg`'s cutoff (or another
bank-selection premise) fails here. -/
theorem vaArgLoad_ovf_at_48 {c bq oq m₂}
    (h : VaArgLoad SemTestsVarargs.X (SemTestsVarargs.apAt 48 0) SemTestsVarargs.ap SemTestsVarargs.intTy c bq oq m₂) :
    bq = 2 := by
  have hn : ∀ {b off m₁ gp ovf reg}, VaListGet (SemTestsVarargs.apAt 48 0) SemTestsVarargs.ap b off m₁ gp ovf reg →
      gp = 48 ∧ ovf = .blk 2 0 .whole := by
    intro b off m₁ gp ovf reg h
    cases h with
    | mk hR hb hd hf₂ _ =>
      cases hR
      rw [SemTestsVarargs.getBytes_at hb,
        show SemTestsVarargs.bytesAt (SemTestsVarargs.apAt 48 0) 0 0 4 = (bytesOfInt 4 48).map .int by decide] at hd
      rw [SemTestsVarargs.getBytes_at hb,
        show SemTestsVarargs.bytesAt (SemTestsVarargs.apAt 48 0) 0 8 8 = ptrFrags (.blk 2 0 .whole) by decide] at hf₂
      obtain ⟨-, hv⟩ := SemTestsVarargs.decode_ints hd
      cases hv
      exact ⟨by decide, SemTestsVarargs.field_frags hf₂⟩
  cases h with
  | reg hw _ hg hle =>
    obtain ⟨rfl, -⟩ := hn hg
    cases hw
    exact absurd hle (by decide)
  | ovf _ _ hg _ hc _ _ _ hl =>
    obtain ⟨-, rfl⟩ := hn hg
    obtain ⟨rfl, rfl⟩ := SemTestsVarargs.cursor_blk hc
    exact (SemTestsVarargs.load_at rfl hl).1
  | sse hcl => exact absurd hcl (by decide)
  | sseOvf hcl => exact absurd hcl (by decide)

/-- **`VaArgLoad`'s bank choice at the other cutoffs**: with `gp_offset`
40 an `int` is read from the register save area (block 1), never the
overflow area, so weakening `VaArgLoad.ovf`'s cutoff fails here; with
`fp_offset` 160 a `double` is read from the register save area, and at
176 from the overflow area (block 2), so weakening either SSE cutoff
fails here. -/
theorem vaArgLoad_banks :
    (∀ {c bq oq m₂}, VaArgLoad SemTestsVarargs.X (SemTestsVarargs.apAt 40 0) SemTestsVarargs.ap
      SemTestsVarargs.intTy c bq oq m₂ → bq = 1) ∧
    (∀ {c bq oq m₂}, VaArgLoad SemTestsVarargs.X (SemTestsVarargs.apF 48 160 0 SemTestsVarargs.mVa)
      SemTestsVarargs.ap SemTestsVarargs.dTy c bq oq m₂ → bq = 1) ∧
    (∀ {c bq oq m₂}, VaArgLoad SemTestsVarargs.X (SemTestsVarargs.apF 48 176 0 SemTestsVarargs.mVa)
      SemTestsVarargs.ap SemTestsVarargs.dTy c bq oq m₂ → bq = 2) := by
  open SemTestsVarargs in
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases h with
    | reg _ _ hg _ hpa hl =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := get_inv (l := bytesOfInt 4 40) (g := 40) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide)
        (by decide) hg
      cases hpa
      rw [commitAdd_blk] at hl
      exact (load_at rfl hl).1
    | ovf hw _ hg hlt =>
      obtain ⟨-, -, -, rfl, -, -⟩ := get_inv (l := bytesOfInt 4 40) (g := 40) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide)
        (by decide) hg
      cases hw
      exact absurd hlt (by decide)
    | sse hcl => exact absurd hcl (by decide)
    | sseOvf hcl => exact absurd hcl (by decide)
  · cases h with
    | reg hw => cases hw
    | ovf hw => cases hw
    | sse _ _ hg _ hpa hl =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := getFp_inv (l := bytesOfInt 4 160) (f := 160) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide)
        (by decide) hg
      cases hpa
      rw [commitAdd_blk] at hl
      exact (load_at rfl hl).1
    | sseOvf _ _ hg hlt =>
      obtain ⟨-, -, -, rfl, -, -⟩ := getFp_inv (l := bytesOfInt 4 160) (f := 160) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide)
        (by decide) hg
      exact absurd hlt (by decide)
  · cases h with
    | reg hw => cases hw
    | ovf hw => cases hw
    | sse _ _ hg hle =>
      obtain ⟨-, -, -, rfl, -, -⟩ := getFp_inv (l := bytesOfInt 4 176) (f := 176) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide)
        (by decide) hg
      exact absurd hle (by decide)
    | sseOvf _ _ hg _ hc hl =>
      obtain ⟨-, -, -, -, rfl, -⟩ := getFp_inv (l := bytesOfInt 4 176) (f := 176) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide)
        (by decide) hg
      obtain ⟨rfl, rfl⟩ := cursor_blk hc
      exact (load_at rfl hl).1

/-- **A `va_arg` step whose argument read touches a volatile object is
undefined at its own placement** (`RedUB.volVaArg` at `Mem.RevealMore.refl`,
through `vaArgLoad_of_red`). -/
theorem volVaArg_of_red {X : Ctx} {ap : Ast.Expr} {ty : QualType} {p : Ptr} {fp m r m'}
    (h : Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m r m')
    (hv : ∀ c bq oq m₂, VaArgLoad X m p ty c bq oq m₂ → ∃ blk, m₂.blocks bq = some blk ∧ VolTouch X none blk oq c.size (fun _ => 255))
    (hs : RedInSlice X.L.target (X.L.enums X.act.unit) (.op (.vaArg ap) ty [.val (.ptr p) fp])) :
    RedUB X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m := by
  obtain ⟨c, bq, oq, m₂, _, hl, -⟩ := vaArgLoad_of_red h
  obtain ⟨blk, hb, ht⟩ := hv c bq oq m₂ hl
  exact .volVaArg .refl hl hb ht hs

/-! ### Whole structures and unions -/

/-- `volatile struct pt` (entry 0 of `SemTestsStructAbi.L`'s table). -/
def vptTy : QualType := .mk (.composite 0) { volatile := true } none
/-- A `volatile struct pt` (16 bytes, all volatile), read through `struct
pt`. -/
def vAggBlk : Block :=
  { SemTestsStructAbi.objWith 16 (.object true) (.int 7) with ty := SemTestsStructAbi.L.declTy 0 vptTy }
def vAggMem : Mem := SemTests.mem1 vAggBlk

theorem vAgg_resolve : vAggMem.Resolve (vAggMem.norm (.blk 0 0 .whole)) 16 8 0 0 :=
  .blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of vAggMem 0 _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))

/-- **A whole read or assignment of a structure through a non-volatile
lvalue of a volatile object is undefined** (`RedUB.volAgg`; the lvalue
names nothing here, so by its candidate referents, `Block.VolAggAt`:
the one structure or union of 16 bytes at the access is `vs` itself,
volatile): `s = *(struct pt *)&vs` and `*(struct pt *)&vs = t`. -/
theorem agg_vol_ub :
    RedUB SemTestsStructAbi.X (.op (.conv .lvalue (SemTestsStructAbi.lv SemTestsStructs.ptTy) false false [])
      SemTestsStructs.ptTy [.loc (.blk 0 0 .whole) []]) vAggMem ∧
    RedUB SemTestsStructAbi.X (.op (.assign (SemTestsStructAbi.lv SemTestsStructs.ptTy)
      (SemTestsStructAbi.rd SemTestsStructs.ptTy)) SemTestsStructs.ptTy
      [.loc (.blk 0 0 .whole) [], .val (.agg SemTestsStructAbi.ones) []]) vAggMem := by
  have hv : vAggBlk.VolAggAt 0 16 :=
    Or.inl (VolFacts.aggExact VolFacts.volDepth (by decide +kernel) (by decide +kernel))
  exact ⟨.volAgg (c := 0) rfl rfl SemTestsStructAbi.pt_novol rfl rfl rfl vAgg_resolve (fun _ _ _ _ h => by cases h) rfl
      hv,
    .volAgg (c := 0) rfl rfl SemTestsStructAbi.pt_novol rfl rfl rfl vAgg_resolve
      (fun _ _ _ _ _ => SemTestsStructAbi.laidOut_flat rfl rfl) rfl hv⟩

def eTyS : QualType := .mk (.composite 11) {} none
def fvTy : QualType := .mk (.composite 0) {} none

/-- `volatile struct e ve` (entry 11 of `SemTestsStructAbi.L`'s table),
8 bytes, all volatile. -/
def veMem : Mem :=
  SemTests.mem1 { SemTestsStructAbi.objWith 8 (.object true) (.int 7) with
    ty := SemTestsStructAbi.L.declTy 0 (.mk (.composite 11) { volatile := true } none) }

/-- **An assignment of a structure whose layout is unknown stays a
refusal**: `*(struct e *)&ve = t` for a `volatile struct e ve` with an
enumerated member (`LaidOut` fails, so `Red.assignAgg` cannot store it,
and `RedUB.volAgg` asks it of an assignment, as `AggNodeIn` does). -/
theorem agg_vol_unlaid_not_ub :
    ¬ RedUB SemTestsStructAbi.X (.op (.assign (SemTestsStructAbi.lv eTyS) (SemTestsStructAbi.rd eTyS)) eTyS
      [.loc (.blk 0 0 .whole) [], .val (.agg SemTestsStructAbi.ones8) []]) veMem := by
  intro h
  cases h with
  | volAgg ha _ _ _ _ _ _ hl =>
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha
    have hl := hl _ _ _ _ rfl
    cases hl with
    | comp hd hs _ =>
      rw [show (SemTestsStructAbi.X.L.comps SemTestsStructAbi.X.act.unit)[11]? = some SemTestsStructAbi.eComp from rfl] at hd
      cases hd
      have := hs { name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 }
        (by simp [SemTestsStructAbi.eComp]) rfl (fun _ h => by cases h)
      exact absurd this (by decide)
    | leaf h _ => exact h 11 rfl
  | placed _ hr _ => exact absurd hr.2.2 (by decide)
  | nullptrAccess hn => cases hn.2
  | volObj ha _ _ hc =>
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha
    rw [show volAccessOf SemTestsStructAbi.X.L.target (SemTestsStructAbi.X.L.enums SemTestsStructAbi.X.act.unit) (SemTestsStructAbi.lv eTyS).ty = none from rfl] at hc; cases hc
  | bitField _ hb => cases hb
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | earlyRead _ _ _ _ hd => simp [RExpr.done] at hd
  | earlyVolObj _ _ _ _ hd => simp [RExpr.done] at hd
  | volCplxStore _ hc => exact hc.elim
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht <;> cases ha
  | _ => skip

/-- `long[2]`, its elements `volatile` when `v` (the frontend keeps an
array's qualifiers on its elements). -/
def arrTy (v : Bool) : QualType := SemTests.fxArr (SemTests.fxQ .long { volatile := v }) 2

/-- A `long v[2]` (16 bytes), `volatile long` elements when `v`, as
unit 0 of `SemTestsStructAbi.L` declares it. -/
def arrBlk (v : Bool) : Block :=
  SemTestsStructAbi.objWith 16 (.object true) (.int 7) (SemTestsStructAbi.L.declTy 0 (arrTy v))
def arrMem (v : Bool) : Mem := SemTests.mem1 (arrBlk v)

theorem arr_resolve (v : Bool) : (arrMem v).Resolve ((arrMem v).norm (.blk 0 0 .whole)) 16 8 0 0 :=
  .blk rfl rfl rfl (by cases v <;> decide) (SemTestsStructAbi.al8 16 _ 8 (Nat.dvd_refl 8))

/-- The read `s = *(struct pt *)v` and the assignment `*(struct pt *)v =
t`, of `v` through `struct pt` (16 bytes, as `v`). -/
def punRead : RExpr :=
  .op (.conv .lvalue (SemTestsStructAbi.lv SemTestsStructs.ptTy) false false []) SemTestsStructs.ptTy
    [.loc (.blk 0 0 .whole) []]
def punAssign : RExpr :=
  .op (.assign (SemTestsStructAbi.lv SemTestsStructs.ptTy) (SemTestsStructAbi.rd SemTestsStructs.ptTy))
    SemTestsStructs.ptTy [.loc (.blk 0 0 .whole) [], .val (.agg SemTestsStructAbi.ones) []]

/-- **A pun of a structure over an array of volatile elements is
undefined** (C17 6.7.3p7): `*(struct pt *)v` for `volatile long v[2]`,
read or assigned. No structure or union of 16 bytes is at offset 0, so
the candidates are the objects containing the copy (`Block.VolAggAt`'s
second case): `v` alone, whose elements are volatile (`arrayQuals`),
though C17 6.7.3p10 leaves the array type itself unqualified. -/
theorem agg_vol_array_pun_ub : RedUB SemTestsStructAbi.X punRead (arrMem true) ∧
    RedUB SemTestsStructAbi.X punAssign (arrMem true) := by
  have hv : (arrBlk true).VolAggAt 0 16 :=
    Or.inr (VolFacts.aggContain VolFacts.volDepth (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact ⟨.volAgg (c := 0) rfl rfl SemTestsStructAbi.pt_novol rfl rfl rfl (arr_resolve true)
      (fun _ _ _ _ h => by cases h) rfl hv,
    .volAgg (c := 0) rfl rfl SemTestsStructAbi.pt_novol rfl rfl rfl (arr_resolve true)
      (fun _ _ _ _ _ => SemTestsStructAbi.laidOut_flat rfl rfl) rfl hv⟩

/-- **The same pun over `long v[2]`, elements not volatile, reduces**:
the read steps (`Red.loadAgg`), so does the assignment
(`Red.assignAgg`), and the copy touches no volatile object (`v`, its
one candidate, is not volatile), so `RedUB.volAgg` does not apply. -/
theorem agg_array_pun_defined :
    (∃ r' m', Red SemTestsStructAbi.X punRead (arrMem false) r' m') ∧
      (∃ r' m', Red SemTestsStructAbi.X punAssign (arrMem false) r' m') ∧
      ¬ VolTouchAgg SemTestsStructAbi.X (some (SemTestsStructAbi.lv SemTestsStructs.ptTy)) (arrBlk false) 0 16 := by
  refine ⟨⟨_, _, .loadAgg (c := 0) (n := 16) (al := 8) rfl SemTestsStructAbi.pt_novol rfl rfl rfl
      (.mk (arr_resolve false) rfl) (fun _ _ ⟨_, hx, _⟩ => by cases hx)⟩, ⟨_, _,
    .assignAgg (c := 0) (n := 16) (al := 8) rfl SemTestsStructAbi.pt_novol rfl rfl rfl ?_
      (SemTestsStructAbi.padStore_refl (SemTestsStructAbi.laidOut_flat rfl rfl) SemTestsStructAbi.ones_def)
      (.mk (arr_resolve false) rfl (by writable_bytes) rfl) ?_ ?_⟩,
    VolFacts.notAggContain VolFacts.volDepth (by decide +kernel) (by decide +kernel)⟩
  · intro i j f g _ hf hg
    rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp [Conflict]
  · intro t _ ⟨x, hx, _⟩; simp at hx
  · exact fun ⟨off', hdrop, _⟩ => by simp [aggTouches, Footprint.base] at hdrop

/-- The local `v`, declared `arrTy v` (`long v[2]`, `volatile long`
elements when `v`), at block 0. -/
def namedArrLocals (v : Bool) : Array LocalVar := #[{ name := "v", type := arrTy v, align := 8, loc := default }]
def namedArrX (v : Bool) : Ctx :=
  ⟨SemTestsStructAbi.L,
    { unit := 0, fn := default, va := none, locals := fun x => if x = "v" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := namedArrLocals v } }⟩

/-- `v`, annotated `struct pt` (as Typed lets an lvalue's annotation
differ from the named object's type, #1208): it names `v` itself. -/
def namedLv : Ast.Expr := .mk (.var (.local "v")) SemTestsStructs.ptTy .lvalue default
def namedRead : RExpr :=
  .op (.conv .lvalue namedLv false false []) SemTestsStructs.ptTy [.loc (.blk 0 0 .whole) []]
def namedAssign : RExpr :=
  .op (.assign namedLv (SemTestsStructAbi.rd SemTestsStructs.ptTy))
    SemTestsStructs.ptTy [.loc (.blk 0 0 .whole) [], .val (.agg SemTestsStructAbi.ones) []]

theorem namedArr_obj (v : Bool) :
    namedObj (namedArrX v) namedLv = some (arrTy v, false, false, fun _ => some (0, some 16)) := by
  cases v <;> rfl

/-- **An aggregate access through a named lvalue whose object is an
array of volatile elements is undefined** (C17 6.7.3p7): the copy of
`struct pt` through `v`, read or assigned, for `volatile long v[2]`.
The designation's own flag is false (the array type is not qualified,
C17 6.7.3p10), but every byte is a volatile element's (`arrayQuals`),
so `VolTouchAgg`'s named branch counts it, as `Block.VolAggAt` does
for the unnamed pun (`agg_vol_array_pun_ub`). -/
theorem agg_named_vol_array_ub : RedUB (namedArrX true) namedRead (arrMem true) ∧
    RedUB (namedArrX true) namedAssign (arrMem true) := by
  have hv : VolTouchAgg (namedArrX true) (some namedLv) (arrBlk true) 0 16 := by
    simp only [VolTouchAgg, Option.bind_some, namedArr_obj]
    simp [hasLayout, arrTy, SemTests.fxArr, SemTests.fxQ, arrayQuals, Quals.union]
  exact ⟨.volAgg (c := 0) rfl rfl SemTestsStructAbi.pt_novol rfl rfl rfl (arr_resolve true)
      (fun _ _ _ _ h => by cases h) rfl hv,
    .volAgg (c := 0) rfl rfl SemTestsStructAbi.pt_novol rfl rfl rfl (arr_resolve true)
      (fun _ _ _ _ _ => SemTestsStructAbi.laidOut_flat rfl rfl) rfl hv⟩

/-- **The same named access over `long v[2]`, elements not volatile,
touches nothing**. -/
theorem agg_named_array_defined : ¬ VolTouchAgg (namedArrX false) (some namedLv) (arrBlk false) 0 16 := by
  simp only [VolTouchAgg, Option.bind_some, namedArr_obj]
  simp [hasLayout, arrTy, SemTests.fxArr, SemTests.fxQ, arrayQuals, Quals.union]

/-- `struct vs a[4]` (16 bytes) for `struct vs { volatile int v; }`:
its elements are not volatile-qualified, though each has a volatile
member. -/
def vsArrBlk : Block :=
  SemTestsStructAbi.objWith 16 (.object true) (.int 7)
    (SemTestsStructAbi.L.declTy 0 (SemTests.fxArr SemTestsStructAbi.vsTy 4))

/-- **An array of non-volatile structures with volatile members is a
non-volatile candidate**: the pun `*(struct pt *)a` over `struct vs
a[4]` touches no volatile object by the candidate fallback, since
`arrayQuals` reads the elements' own qualifiers, not their members'.
This is the documented more-defined case of docs/C-SEMANTICS.md
(c17-1048-3), kept by ruling (i). -/
theorem agg_struct_vol_member_array_pun_defined :
    ¬ VolTouchAgg SemTestsStructAbi.X (some (SemTestsStructAbi.lv SemTestsStructs.ptTy)) vsArrBlk 0 16 :=
  VolFacts.notAggContain VolFacts.volDepth (by decide +kernel) (by decide +kernel)

/-- The source lvalue `*(struct pt *)v` itself, for the local `v` of
`namedArrX v`: `v` decayed (`arrayDecay`), converted to `struct pt *`
(`pointerToPointer`, a cast), dereferenced. -/
def castPunLv (v : Bool) : Ast.Expr :=
  let el := SemTests.fxQ .long { volatile := v }
  let decayed : Ast.Expr :=
    .mk (.conv .arrayDecay (.mk (.var (.local "v")) (arrTy v) .lvalue default) false false [])
      (.mk (.pointer el) {} none) .rvalue default
  .mk (.deref (.mk (.conv .pointerToPointer decayed true false []) (.mk (.pointer SemTestsStructs.ptTy) {} none)
    .rvalue default) false) SemTestsStructs.ptTy .lvalue default

/-- **The cast pun designates nothing, so the fallback judges it**:
`*(struct pt *)v` keeps no designation of `v` (`namedObj` is `none`
through the decay, the cast and the dereference), and over `volatile
long v[2]` its read is `RedUB` (C17 6.7.3p7) by `Block.VolAggAt`, over
`long v[2]` touches nothing. -/
theorem agg_cast_pun_fallback :
    namedObj (namedArrX true) (castPunLv true) = none ∧ namedObj (namedArrX false) (castPunLv false) = none ∧
      RedUB (namedArrX true) (.op (.conv .lvalue (castPunLv true) false false []) SemTestsStructs.ptTy
        [.loc (.blk 0 0 .whole) []]) (arrMem true) ∧
      ¬ VolTouchAgg (namedArrX false) (some (castPunLv false)) (arrBlk false) 0 16 := by
  have h1 : namedObj (namedArrX true) (castPunLv true) = none := by decide +kernel
  have h0 : namedObj (namedArrX false) (castPunLv false) = none := by decide +kernel
  have hv : (arrBlk true).VolAggAt 0 16 :=
    Or.inr (VolFacts.aggContain VolFacts.volDepth (by decide +kernel) (by decide +kernel) (by decide +kernel))
  refine ⟨h1, h0, .volAgg (c := 0) (blk := arrBlk true) rfl rfl SemTestsStructAbi.pt_novol rfl rfl rfl (arr_resolve true)
      (fun _ _ _ _ h => by cases h) ?_ ?_, ?_⟩
  · rfl
  · simp only [VolTouchAgg, Option.bind_some, h1]; exact hv
  · simp only [VolTouchAgg, Option.bind_some, h0]
    exact VolFacts.notAggContain VolFacts.volDepth (by decide +kernel) (by decide +kernel)

/-- 16 bytes with no declared type (`.untyped`), so that the candidate
fallback (`Block.VolAggAt`) is false there. -/
def untypedBlk : Block := SemTestsStructAbi.objWith 16 (.object true) (.int 7) .untyped

/-- **The named branch, not the fallback, decides** the named access of
`agg_named_vol_array_ub`. Over a synthetic block with no declared type,
where the fallback gives false, the named branch alone counts the
volatile elements of `v`'s declared type. A rule that always fell back
to `Block.VolAggAt` would fail this test. -/
theorem agg_named_branch_not_fallback :
    VolTouchAgg (namedArrX true) (some namedLv) untypedBlk 0 16 ∧ ¬ untypedBlk.VolAggAt 0 16 := by
  refine ⟨?_, fun h => h⟩
  simp only [VolTouchAgg, Option.bind_some, namedArr_obj]
  simp [hasLayout, arrTy, SemTests.fxArr, SemTests.fxQ, arrayQuals, Quals.union, untypedBlk,
    SemTestsStructAbi.objWith]

/-- `struct fv { double d; char c; volatile unsigned char tail[]; }`:
16 bytes, `tail` at 9. -/
def fvComp : Composite :=
  { tag := some "fv", isUnion := false,
    members := #[{ name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 },
      { name := some "c", type := .mk (.int .char) {} none, offset := 8, align := 1 },
      { name := some "tail", type := .mk (.array (.mk (.int .uchar) { volatile := true } none) .incomplete) {} none,
        offset := 9, align := 1 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := true, packed := false }

/-- `union fu { struct fv s; double d; }`: 16 bytes. -/
def fuComp : Composite :=
  { tag := some "fu", isUnion := true,
    members := #[{ name := some "s", type := .mk (.composite 0) {} none, offset := 0, align := 8 },
      { name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def fvP : Program where
  target := "x86_64-linux"
  composites := #[fvComp, fuComp]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def Xfv : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [fvP] }, { unit := 0, fn := default, body := default, locals := fun _ => none, va := none }⟩

def Xfvs : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [fvP] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "s" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "s", type := fvTy, align := 8, loc := default }] } }⟩

/-- The defining unit's `struct fv { double d; char c; volatile unsigned
char tail[1]; }`, and `s`'s block, of that type: byte 9 volatile. -/
def fv1Comp : Composite :=
  { fvComp with
    members := #[{ name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 },
      { name := some "c", type := .mk (.int .char) {} none, offset := 8, align := 1 },
      { name := some "tail", type := .mk (.array (.mk (.int .uchar) { volatile := true } none) (.fixed 1)) {} none,
        offset := 9, align := 1 }],
    hasFlexibleArray := false }
def fv1Blk : Block :=
  { blk 16 with align := 8,
                ty := .declared { target := .x86_64_linux, unit := 0, comps := #[fv1Comp], enums := #[], type := fvTy } }

/-- **A named object's volatile parts are also the block's volatile
bits** (`VolTouch`'s designated case asks `Block.VolBits` in them): when
another unit defines `s` as `struct fv` with `tail[1]` instead of
`tail[]` (compatible, both 16 bytes), the block's volatile bits, from
the definition's type, are byte 9's only, and an access of byte 10
through `s` reads padding, though this unit's layout makes bytes 9 to 16
volatile. -/
theorem named_block_mask :
    ¬ VolTouch Xfvs (some (.mk (.var (.local "s")) fvTy .lvalue default)) fv1Blk 10 1 (fun _ => 255) ∧
      VolTouch Xfvs (some (.mk (.var (.local "s")) fvTy .lvalue default)) fv1Blk 9 1 (fun _ => 255) := by
  refine ⟨fun h => ?_, Or.inr ⟨(9, 16), by decide, Block.volBits_255 9 (by decide) (by decide) (by decide +kernel)⟩⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- An object of type `t` (`struct fv`, or `union fu` holding one), so
with a volatile flexible array member. -/
def fvMem (t : QualType) : Mem :=
  SemTests.mem1 { SemTestsStructAbi.objWith 16 (.object true) (.int 7) with ty := Xfv.L.declTy 0 t }

def fuTy : QualType := .mk (.composite 1) {} none

/-- **A whole read of a structure or union with a volatile flexible
array member is not undefined** (C17 6.7.2.1p18: the copy ignores the
member; `Block.VolAggAt`): `s = *p` for a `struct fv` whose `tail` is
volatile refers to the structure, not volatile, and so does `w = *q`
for a `union fu` holding such a structure, to the union. -/
theorem agg_vol_flex_not_ub (ty : QualType) (hty : ty = fvTy ∨ ty = fuTy) :
    ¬ RedUB Xfv (.op (.conv .lvalue (SemTestsStructAbi.lv ty) false false []) ty [.loc (.blk 0 0 .whole) []]) (fvMem ty) := by
  intro h
  rcases hty with rfl | rfl <;>
  cases h with
  | volAgg ha _ _ hc hn _ hr _ hb hv =>
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl, rfl⟩ := ha
    cases hc
    obtain rfl : _ = 16 := Option.some.inj (hn.symm.trans rfl)
    simp only [fvMem, SemTests.mem1] at hb; split at hb <;> cases hb
    cases hr with
    | blk _ _ _ _ _ =>
      exact absurd hv (VolFacts.not_touchAgg_of rfl (VolFacts.notAggExact VolFacts.volDepth (by decide +kernel)))
  | placed _ hr _ => exact absurd hr.2.2 (by decide)
  | nullptrAccess hn => cases hn.2
  | volObj ha _ _ hc =>
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha
    first
    | (rw [show volAccessOf Xfv.L.target (Xfv.L.enums Xfv.act.unit) (SemTestsStructAbi.lv fvTy).ty = none from rfl] at hc; cases hc)
    | (rw [show volAccessOf Xfv.L.target (Xfv.L.enums Xfv.act.unit) (SemTestsStructAbi.lv fuTy).ty = none from rfl] at hc; cases hc)
  | bitField _ hb => cases hb
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volCplxLoad _ hc => exact hc.elim
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht <;> cases ha
  | _ => skip

/-- `struct sf { _Alignas(4) char a; char b; volatile unsigned char
tail[]; }`: 4 bytes, `tail` at 2. -/
def sfComp : Composite :=
  { tag := some "sf", isUnion := false,
    members := #[{ name := some "a", type := .mk (.int .char) {} none, offset := 0, align := 4 },
      { name := some "b", type := .mk (.int .char) {} none, offset := 1, align := 1 },
      { name := some "tail", type := .mk (.array (.mk (.int .uchar) { volatile := true } none) .incomplete) {} none,
        offset := 2, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := true, packed := false }

/-- `union uf { struct sf s; unsigned i; }`: 4 bytes. -/
def ufComp : Composite :=
  { tag := some "uf", isUnion := true,
    members := #[{ name := some "s", type := .mk (.composite 0) {} none, offset := 0, align := 4 },
      { name := some "i", type := uintTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `union ub { struct sf s; unsigned : 24; }`: 4 bytes. -/
def ubComp : Composite :=
  { tag := some "ub", isUnion := true,
    members := #[{ name := some "s", type := .mk (.composite 0) {} none, offset := 0, align := 4 },
      { name := none, type := uintTy, offset := 0, align := 4,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 24, «signed» := false } }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `union __attribute__((packed)) pb { unsigned bit : 1; }`: 1 byte. -/
def pbComp : Composite :=
  { tag := some "pb", isUnion := true,
    members := #[
      { name := some "bit", type := uintTy, offset := 0, align := 1,
        bitField := some { unitOffset := 0, unitSize := 1, bitPos := 0, width := 1, «signed» := false } }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := true }

def pbTy : QualType := .mk (.composite 3) {} none

/-- `struct spb { union pb u; volatile unsigned char c; }`: 2 bytes. -/
def spbComp : Composite :=
  { tag := some "spb", isUnion := false,
    members := #[{ name := some "u", type := pbTy, offset := 0, align := 1 },
      { name := some "c", type := .mk (.int .uchar) { volatile := true } none, offset := 1, align := 1 }],
    size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false }

def spbTy : QualType := .mk (.composite 4) {} none

def ufTy : QualType := .mk (.composite 1) {} none

def ufP : Program where
  target := "x86_64-linux"
  composites := #[sfComp, ufComp, ubComp, pbComp, spbComp]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def Xuf : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [ufP] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "u" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "u", type := ufTy, align := 4, loc := default }] } }⟩

def Xspb : Ctx :=
  ⟨{ target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [ufP] },
    { unit := 0, fn := default, va := none, locals := fun x => if x = "s" then some 0 else none,
      body := { params := #[], body := .block #[] #[], locals := #[{ name := "s", type := spbTy, align := 1, loc := default }] } }⟩

/-- `s.u`, the `union pb` of a `struct spb s`. -/
def sU : Ast.Expr := .mk (.member (.mk (.var (.local "s")) spbTy .lvalue default) 4 0) pbTy .lvalue default

/-- `u`, a `union uf`. -/
def varUf : Ast.Expr := .mk (.var (.local "u")) ufTy .lvalue default

/-- `u`'s block, a `union uf`. -/
def ufBlk : Block := { blk 4 with ty := Xuf.L.declTy 0 ufTy }

/-- **A whole copy of a named union is judged by the object, not its
members' bytes** (`VolTouchAgg`): `v = u` for a `union uf u` copies
bytes 0 to 4, `i`'s, which `s.tail`'s bytes 2 to 4 overlap, yet it is not
undefined, as `u` is not defined `volatile` (C17 6.5.2.3p3 makes the
copy of whichever member is stored). A scalar access of those bytes
through `u` touches no volatile bit either (`VolTouch`): each bit of
`s.tail`'s is also `i`'s, which is not volatile. The copy touches
nothing even in a block each of whose bits is volatile
(`SemTestsVolatile.vB`), where `s.tail`'s bytes, judged as a scalar
access's are, would be. -/
theorem agg_vol_union_member_not_ub :
    ¬ VolTouch Xuf (some varUf) ufBlk 0 4 (fun _ => 255) ∧
    ¬ VolTouchAgg Xuf (some varUf) ufBlk 0 4 ∧
    ¬ VolTouchAgg Xuf (some varUf) (SemTestsVolatile.vB 4) 0 4 := by
  refine ⟨fun h => ?_, fun h => (by rcases h with h | h <;> revert h <;> decide),
    fun h => by rcases h with h | h <;> revert h <;> decide⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `*p`, for `union uf *p`: it names no object. -/
def starPuf : Ast.Expr :=
  .mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) (.mk (.pointer ufTy) {} none) .lvalue default) false false [])
    (.mk (.pointer ufTy) {} none) .rvalue default) false) ufTy .lvalue default

/-- **Through a pointer, such a copy is judged by its candidate
referents** (`Block.VolAggAt`): `v = *p` with `p = &u` may refer to
`u` or `u.s`, the structures and unions of 4 bytes at the access, not
volatile, so it touches nothing, as C17 has it (6.7.2.1p18: the copy leaves `s.tail`
out). -/
theorem union_ptr_copy_flex_not_touch : ¬ VolTouchAgg Xuf (some starPuf) ufBlk 0 4 :=
  VolFacts.not_touchAgg_of rfl (VolFacts.notAggExact VolFacts.volDepth (by decide +kernel))

/-- **A copy of a named union with a bit-field is judged by the
object**: `t = s.u` for a `struct spb s`, of the one byte of `union pb`,
is judged by `s.u`, not volatile, and does not reach the volatile `s.c`
at byte 1 (`VolTouchAgg`). -/
theorem agg_named_bitfield_union_not_touch :
    ¬ VolTouchAgg Xspb (some sU) { blk 2 with ty := Xspb.L.declTy 0 spbTy } 0 1 :=
  fun h => by rcases h with h | h <;> revert h <;> decide

/-! ### Atomic operations -/

def aIntTy : QualType := .mk (.atomic (.int .int) 4 4) {} none

/-- `atomic_compare_exchange_strong(&a, (int *)(void *)&v, 1)` for an
`_Atomic int a` (block 1) and a `volatile int v` (block 0, at 4): the
`expected` lvalue, an `int`, reads `v`'s bytes. -/
def avCas : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) (rv intTy) false .seqCst .seqCst false false) intTy
    [.loc (.blk 1 0 .whole) [], .loc (.blk 0 4 .whole) [], .val (.int 1) []]

/-- Block 0, the `expected` object `v`'s, of the declared type `ty` (as
`mem 8 seven`: `volatile int[2]`, or its plain `int[2]`), and block 1,
`a`, not volatile. -/
def avMem (ty : DeclTy) : Mem :=
  { blocks := fun b => if b = 0 then some (blk 8 seven ty)
      else if b = 1 then some { blk 4 with ty := SemTests.fixTy aIntTy } else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem avMem_resolve (ty : DeclTy) : (avMem ty).Resolve (.blk 0 4 .whole) 4 4 0 4 :=
  .blk rfl rfl rfl (by simp [blk]) (aligned0 rfl rfl (by decide))

/-- **A compare-exchange's read of `*expected` through a non-volatile
lvalue of an object defined `volatile` is undefined** (C17 6.7.3p6;
`expected` is a `C *`, 7.17.7.4p1; `AtomicUBSome.volExpected`), though
the atomic object `a` is not volatile. -/
theorem atomic_vol_expected_ub (a : Act) : AtomicUBSome ⟨L, a⟩ avCas (avMem SemTestsVolatile.vI2) :=
  .volExpected rfl rfl rfl (avMem_resolve _) rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))

/-- **With a plain `expected`, `volExpected` does not apply**: the bytes
it would resolve, `v`'s, touch no volatile object when `v`'s block has
none (the object operand is not judged by its bytes, *Atomics*). That
the rule then gives no undefined behaviour is
`SemTestsAtomics.cas_weak_writable_no_ub`. -/
theorem atomic_plain_expected_not_touch (a : Act) :
    ¬ VolTouch ⟨L, a⟩ (some (lv intTy)) { blk 8 seven with ty := SemTests.fxInts 2 } 4 4 (fun _ => 255) := by
  exact Block.not_volBits_of_volFree (by decide +kernel) _ _ _

end VerifiedCC.C.SemTestsVolCases
