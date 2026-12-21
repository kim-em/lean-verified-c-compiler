/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCharMember

/-!
# Member accesses through a converted pointer (`C.MemberRepr`, #599 C1)

A member access whose structure or union is reached through a converted
pointer is flagged by the syntax (`lvRepr`, `memberBaseCast`). The access
rules record `MemberRepr m b off e` instead, which clears the flag of a
member path (`memberPath`) where the block's declared type is the path's
first composite, the block has its size, the path has at most one
element step, and it leads to a scalar
of the access's type at the offset (`pathAt`), or where the block has no
declared type (docs/C-SEMANTICS.md, *Byte accesses through a member*, `c17-171`).
These tests check the flag against particular block layouts:

* the expat shape, `((const struct ne *)enc)->type[i]` for a declared
  `struct ne { int minBytes; unsigned char type[256]; }`: cleared at
  elements 7 and 255 (`expat_member_repr`, `expat_last_element`), kept at
  a byte of `minBytes` (`expat_mismatch`);
* the union back-cast, `((union u *)&g.i)->c` for a declared `union u g`:
  cleared (`backcast_member_repr`), so a byte read with a pending store to
  `g.i` in its designator does not clash (`backcast_pending_wide_ok`, a
  `WriteClash` fixture), and so do its assignment, compound assignment
  and increment (`backcast_assign_pending_wide_ok`,
  `backcast_compound_pending_wide_ok`, `backcast_incdec_pending_wide_ok`);
* kept where the aggregate is absent, `((struct pt *)&g.i)->c` in the
  same `union u` (`absent_aggregate_repr`), for one past a scalar member,
  `*(&g.c + 1)` (`scalar_one_past_repr`), and for an element past its
  member array, `((union v *)&h.i)->s.a[1]`, whose bytes are `h.s.b`'s
  (`element_past_array_repr`; `h.s.a[0]` and `h.s.b` are cleared,
  `element_in_array_member_repr`, `next_member_repr`), and for an index
  after an index, `*(((union v *)&h.i)->s.a + 2 - 2)` (`nested_index_repr`);
* kept where the path's first composite is a member of the declared
  object, whose instance the offset does not determine: in a declared
  `struct pair { union w x, y; } p`, `((union w *)&p.y.i)->a[-4]` at
  `p.x.a[0]`'s byte (`other_instance_repr`) and `((union w *)&p.x.i +
  1)->c` at `p.y.c`'s (`one_past_root_repr`); where a path restarts after
  a rejected step, `(((union z *)&k.i)->arr + 2 - 2)->b`
  (`restart_after_index_repr`); where the path's composite is another
  union of the same layout, `((union q *)&g2.i)->d` (`other_union_repr`);
  and where the block is larger than its declared type
  (`oversized_block_repr`);
* kept for a path with two element steps (`a[0][2]` at `a[1][0]`'s byte,
  `two_index_repr`; also the in-bounds `a[1][0]`, an interim limit), and
  where the pointer a path starts from is not tied to an object by the
  syntax (`ptrRoot`): `((union u *)(&g.c + 2 - 2))->c` (`arith_root_repr`),
  `((union w *)&((struct fake *)&g2.i)->first)->c` (`fake_root_repr`);
* cleared for the direct decay `*((union v *)&h.i)->s.a` and for
  `*&((union u *)&g.i)->c` (`decay_member_repr`, `deref_addr_repr`);
* a raw dereference keeps `lvRepr`'s flag (`raw_deref_repr`);
* at the leaf, an offset inside a multibyte member and an access type
  other than the member's keep the flag (`leaf_interior_repr`,
  `leaf_type_repr`);
* admitted, `c17-171` case (c): a root from a pointer read from an
  object, however formed, is cleared: `((union u *)&p->b)->c`,
  `((union u *)p->b)->c` for a `p` converted from `&g.i`, and
  `((union u *)p)->c` for `p = &((struct F *)&g.i)->b`
  (`loaded_addr_root_repr`, `loaded_decay_root_repr`,
  `stored_fake_root_repr`), while the inline `fake_root_repr` stays flagged;
* in `malloc`ed storage, with no declared type, and in storage whose
  declared type is not available, the flag is cleared
  (`untyped_member_repr`, `unknown_member_repr`).
-/

namespace VerifiedCC.C.SemTestsMemberRepr

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy blk0 mem1)
open VerifiedCC.C.SemTestsStructs (X ex unionObj union_pun_low_byte charTy uTy)

def ucharTy : QualType := .mk (.int .uchar) {} none
def pTy (t : QualType) : QualType := .mk (.pointer t) {} none
def rv (n : ExprNode) (t : QualType) : Ast.Expr := .mk n t .rvalue default

/-! ### The expat shape -/

def neArrTy : QualType := .mk (.array ucharTy (.fixed 256)) {} none

def neComp : Composite :=
  { tag := some "ne", isUnion := false,
    members := #[{ name := some "minBytes", type := intTy, offset := 0, align := 4 },
      { name := some "type", type := neArrTy, offset := 4, align := 1 }],
    size := 260, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def neTy : QualType := .mk (.composite 0) {} none

/-- A declared `struct ne` object. -/
def neMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[neComp], enums := #[], type := neTy })
    260 4 (.object true) .unit none false)

/-- `((const struct ne *)enc)->type[i]`, `enc` a `const void *` read from
its parameter (`conv .lvalue`), the aggregate and the element `const`
(C17 6.5.2.3p4, 6.7.3p9; the array type itself unqualified) and `i` read
through an lvalue conversion, as the frontend gives them. -/
def cucharTy : QualType := .mk (.int .uchar) { const := true } none
def cneTy : QualType := .mk (.composite 0) { const := true } none
def cneArrTy : QualType := .mk (.array cucharTy (.fixed 256)) {} none
def expatE : Ast.Expr :=
  let cvoidP := pTy (.mk .void { const := true } none)
  let enc := rv (.conv .lvalue (ex (.var (.local "enc")) cvoidP) false false) cvoidP
  let cast := rv (.conv .pointerToPointer enc true false) (pTy cneTy)
  let mem := ex (.member (ex (.deref cast false) cneTy) 0 1) cneArrTy
  let decay := rv (.conv .arrayDecay mem false false) (pTy cucharTy)
  ex (.deref (rv (.ptrAdd decay (rv (.conv .lvalue (ex (.var (.local "i")) intTy) false false) intTy) 1 false) (pTy cucharTy)) true) cucharTy

/-- The syntax flags it: the structure is reached through a conversion. -/
theorem expat_lvRepr : lvRepr expatE = true := by decide +kernel

/-- Element 7 of `type`, at offset 11, is there: no representation access. -/
theorem expat_member_repr : MemberRepr neMem 0 11 expatE = false := by decide +kernel

/-- Offset 1 is a byte of `minBytes`, no element of `type`: still flagged. -/
theorem expat_mismatch : MemberRepr neMem 0 1 expatE = true := by decide +kernel

/-! ### The union back-cast -/

def gI : Ast.Expr := ex (.member (ex (.var (.global "g")) uTy) 3 0) intTy

/-- `((union u *)&g.i)->c`. -/
def backcastC : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem backcast_lvRepr : lvRepr backcastC = true := by decide +kernel

/-- `union u`'s member `c` is at offset 0 of the declared `g`. -/
theorem backcast_member_repr : MemberRepr unionObj 0 0 backcastC = false := by decide +kernel

/-- A `WriteClash` fixture: with a store to `g.i` pending in its
designator's footprint, the byte read of `((union u *)&g.i)->c` does not
clash with it and steps. -/
theorem backcast_pending_wide_ok :
    Red X (.op (.conv .lvalue backcastC false false) charTy [.loc (.blk 0 0) [⟨true, 0, 0, 4, false, false, false, .plain⟩]])
      unionObj (.val (.int 4) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 1, false, false, false, .plain⟩]) unionObj := by
  have h := Red.load (X := X) (e := backcastC) (cst := false) (fe := false) (ty := charTy)
    (fp := [⟨true, 0, 0, 4, false, false, false, .plain⟩]) rfl rfl (.ofLoad union_pun_low_byte (by simp)) ?_
  · rw [backcast_member_repr] at h; exact h
  · rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide

/-! The other scalar rules record the cleared flag too. Each steps with a
store to `g.i` pending in the footprint, which a flagged byte access
would clash with (`SemTestsCharMember`'s `derefQ` fixtures). -/

/-- The pending four-byte store to `g.i`. -/
def wI : Touch := ⟨true, 0, 0, 4, false, false, false, .plain⟩
/-- The flag the rules record for the byte; `backcast_member_repr`. -/
abbrev rC : Bool := MemberRepr unionObj 0 0 backcastC

/-- `((union u *)&g.i)->c = 5` (`Red.assign`). -/
theorem backcast_assign_pending_wide_ok : ∃ m', Red X (.op (.assign backcastC (rv (.intConst 5) charTy)) charTy
    [.loc (.blk 0 0) [], .val (.int 5) [wI]]) unionObj
    (.val (.int 5) [wI, ⟨true, 0, 0, 1, false, false, rC, .plain⟩]) m' :=
  ⟨_, .assign (c := .int 1 true) (al := 1) rfl rfl (SemTestsCharMember.noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl rfl)
    (by rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide)⟩

/-- `((union u *)&g.i)->c += (g.i = 2, 1)` (`Red.compound`): the
implicit read does not conflict with the store in the right operand. -/
theorem backcast_compound_pending_wide_ok : ∃ m', Red X (.op (.compoundAssign .add (.signed 32) backcastC (rv (.intConst 1) intTy) intTy
    .intPromotion .assign false) charTy [.loc (.blk 0 0) [], .val (.int 1) [wI]]) unionObj
    (.val (.int 5) [wI, ⟨false, 0, 0, 1, false, false, rC, .plain⟩, ⟨true, 0, 0, 1, false, false, rC, .plain⟩]) m' :=
  ⟨_, .compound (c := .int 1 true) (al := 1) (s := true) (w := 32) (m₁ := unionObj) (m₂ := unionObj) (m₃ := unionObj)
    rfl rfl ⟨SemTestsCharMember.noConflict_nil_left _, by rw [backcast_member_repr]; unfold Conflict Touch.Same; decide⟩ (.ofLoad union_pun_low_byte (by simp))
    (.int (.inl rfl) rfl rfl) rfl rfl (.int (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl rfl)
    (by rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide)⟩

/-- `++((union u *)&g.i)->c` (`Red.incDec`). -/
theorem backcast_incdec_pending_wide_ok : ∃ m', Red X (.op (.incDec true true backcastC (.signed 32) intTy false) charTy
    [.loc (.blk 0 0) [wI]]) unionObj
    (.val (.int 5) [wI, ⟨false, 0, 0, 1, false, false, rC, .plain⟩, ⟨true, 0, 0, 1, false, false, rC, .plain⟩]) m' :=
  ⟨_, .incDec (c := .int 1 true) (al := 1) (kl := .char) (kc := .int) (r := 5) rfl rfl rfl rfl rfl
    (.ofLoad union_pun_low_byte (by simp))
    (by decide) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl rfl)
    (by rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide)⟩

/-- The recorded flag is the cleared one. -/
theorem rC_false : rC = false := backcast_member_repr

/-- `*q`, a raw dereference, keeps its flag in the same block. -/
theorem raw_deref_repr : MemberRepr unionObj 0 0 SemTestsCharMember.derefQ = true := by decide +kernel

/-! ### Storage with no declared type -/

/-- A `malloc`ed block of 4 bytes. -/
def heapMem : Mem := mem1 (blk0 .untyped 4 16 (.object true) .unit none false)

theorem untyped_member_repr : MemberRepr heapMem 0 0 backcastC = false := by decide +kernel

/-- Element 255 of `type`, its last, at offset 259: cleared. -/
theorem expat_last_element : MemberRepr neMem 0 259 expatE = false := by decide +kernel

/-! ### Paths the declared layout does not hold -/

/-- `((struct pt *)&g.i)->c`: `struct pt`'s `char c` is at offset 0, as
`union u`'s `c` is, but no `struct pt` is in `g` (C17 6.5.2.3p4): kept. -/
def absentC : Ast.Expr :=
  let ptTy' : QualType := .mk (.composite 0) {} none
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false) (pTy ptTy')
  ex (.member (ex (.deref cast false) ptTy') 0 0) charTy

theorem absent_aggregate_lvRepr : lvRepr absentC = true := by decide +kernel
theorem absent_aggregate_repr : MemberRepr unionObj 0 0 absentC = true := by decide +kernel

/-- `*(&g.c + 1)`: one past the scalar `g.c` (C17 6.5.6p8) is no element
of a member array: kept, though `union u` has no byte there either way. -/
def onePastC : Ast.Expr :=
  ex (.deref (rv (.ptrAdd (rv (.addrOf SemTestsCharMember.gMemberC) (pTy charTy))
    (rv (.intConst 1) intTy) 1 false) (pTy charTy)) true) charTy

theorem scalar_one_past_lvRepr : lvRepr onePastC = true := by decide +kernel
theorem scalar_one_past_path : memberPath onePastC = none := by decide +kernel
theorem scalar_one_past_repr : MemberRepr unionObj 0 1 onePastC = true := by decide +kernel

/-- `union v { int i; struct s { unsigned char a[1], b; } s; }`. -/
def ucArr1 : QualType := .mk (.array ucharTy (.fixed 1)) {} none
def sComp : Composite :=
  { tag := some "s", isUnion := false,
    members := #[{ name := some "a", type := ucArr1, offset := 0, align := 1 },
      { name := some "b", type := ucharTy, offset := 1, align := 1 }],
    size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false }
def sTy : QualType := .mk (.composite 0) {} none
def vComp : Composite :=
  { tag := some "v", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "s", type := sTy, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def vTy : QualType := .mk (.composite 1) {} none

/-- A declared `union v h`. -/
def vMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[sComp, vComp], enums := #[], type := vTy })
    4 4 (.object true) .unit none false)

/-- `((union v *)&h.i)->s`. -/
def hS : Ast.Expr :=
  let hI := ex (.member (ex (.var (.global "h")) vTy) 1 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf hI) (pTy intTy)) true false) (pTy vTy)
  ex (.member (ex (.deref cast false) vTy) 1 1) sTy

/-- `((union v *)&h.i)->s.a[k]`. -/
def hSA (k : Int) : Ast.Expr :=
  let mem := ex (.member hS 0 0) ucArr1
  let decay := rv (.conv .arrayDecay mem false false) (pTy ucharTy)
  ex (.deref (rv (.ptrAdd decay (rv (.intConst k) intTy) 1 false) (pTy ucharTy)) true) ucharTy

/-- `((union v *)&h.i)->s.b`. -/
def hSB : Ast.Expr := ex (.member hS 0 1) ucharTy

theorem element_past_array_lvRepr : lvRepr (hSA 1) = true := by decide +kernel
/-- `a[1]` is past `a` (C17 6.5.2.1p2, 6.5.6p8), at `h.s.b`'s byte: kept. -/
theorem element_past_array_repr : MemberRepr vMem 0 1 (hSA 1) = true := by decide +kernel
/-- `a[0]`, at offset 0: cleared. -/
theorem element_in_array_member_repr : MemberRepr vMem 0 0 (hSA 0) = false := by decide +kernel
/-- `s.b`, at offset 1: cleared. -/
theorem next_member_repr : MemberRepr vMem 0 1 hSB = false := by decide +kernel

/-- `*(((union v *)&h.i)->s.a + 2 - 2)`: `a + 2` is beyond one past `a`
(C17 6.5.6p8), though the result is back at `a[0]`; an index after an
index is no step of a member path: kept. -/
def hSA22 : Ast.Expr :=
  let mem := ex (.member hS 0 0) ucArr1
  let decay := rv (.conv .arrayDecay mem false false) (pTy ucharTy)
  let up := rv (.ptrAdd decay (rv (.intConst 2) intTy) 1 false) (pTy ucharTy)
  ex (.deref (rv (.ptrAdd up (rv (.intConst 2) intTy) 1 true) (pTy ucharTy)) true) ucharTy

theorem nested_index_lvRepr : lvRepr hSA22 = true := by decide +kernel
theorem nested_index_repr : MemberRepr vMem 0 0 hSA22 = true := by decide +kernel

/-- Storage whose declared type is not available. -/
def unknownMem : Mem := mem1 (blk0 .unknown 4 16 (.object true) .unit none false)

theorem unknown_member_repr : MemberRepr unknownMem 0 0 backcastC = false := by decide +kernel

/-- A block of 8 bytes declared as the 4-byte `union u`: the member access
fits at offsets 0 to 4, so the offset does not determine the instance. -/
def bigMem : Mem := mem1 (blk0 SemTestsStructs.uDecl 8 4 (.object true) .unit none false)

theorem oversized_block_repr : MemberRepr bigMem 0 0 backcastC = true := by decide +kernel

/-! ### A path's composite inside the declared object -/

/-- `union w { int i; char c; unsigned char a[2]; }` and
`struct pair { union w x, y; }`. -/
def ucArr2 : QualType := .mk (.array ucharTy (.fixed 2)) {} none
def wComp : Composite :=
  { tag := some "w", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "c", type := charTy, offset := 0, align := 1 },
      { name := some "a", type := ucArr2, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def wTy : QualType := .mk (.composite 0) {} none
def pairComp : Composite :=
  { tag := some "pair", isUnion := false,
    members := #[{ name := some "x", type := wTy, offset := 0, align := 4 },
      { name := some "y", type := wTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def pairTy : QualType := .mk (.composite 1) {} none

/-- A declared `struct pair p`. -/
def pairMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[wComp, pairComp], enums := #[], type := pairTy })
    8 4 (.object true) .unit none false)

/-- `(union w *)&p.<j>.i`. -/
def pCast (j : Nat) : Ast.Expr :=
  let pj := ex (.member (ex (.var (.global "p")) pairTy) 1 j) wTy
  rv (.conv .pointerToPointer (rv (.addrOf (ex (.member pj 0 0) intTy)) (pTy intTy)) true false) (pTy wTy)

/-- `((union w *)&p.y.i)->a[-4]`: past `p.y.a`'s start (C17 6.5.6p8), at
`p.x.a[0]`'s byte, offset 0. -/
def otherInst : Ast.Expr :=
  let mem := ex (.member (ex (.deref (pCast 1) false) wTy) 0 2) ucArr2
  let decay := rv (.conv .arrayDecay mem false false) (pTy ucharTy)
  ex (.deref (rv (.ptrAdd decay (rv (.intConst 4) intTy) 1 true) (pTy ucharTy)) true) ucharTy

theorem other_instance_lvRepr : lvRepr otherInst = true := by decide +kernel
theorem other_instance_repr : MemberRepr pairMem 0 0 otherInst = true := by decide +kernel

/-- `((union w *)&p.x.i + 1)->c`: one past `p.x` (C17 6.5.6p8), at
`p.y.c`'s byte, offset 4. -/
def onePastRoot : Ast.Expr :=
  let q := rv (.ptrAdd (pCast 0) (rv (.intConst 1) intTy) 4 false) (pTy wTy)
  ex (.member (ex (.deref q false) wTy) 0 1) charTy

theorem one_past_root_lvRepr : lvRepr onePastRoot = true := by decide +kernel
theorem one_past_root_repr : MemberRepr pairMem 0 4 onePastRoot = true := by decide +kernel

/-- `union z { int i; struct s arr[1]; }`, `struct s` as above. -/
def sArr1 : QualType := .mk (.array sTy (.fixed 1)) {} none
def zComp : Composite :=
  { tag := some "z", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "arr", type := sArr1, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def zTy : QualType := .mk (.composite 1) {} none

/-- A declared `union z k`. -/
def zMem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[sComp, zComp], enums := #[], type := zTy })
    4 4 (.object true) .unit none false)

/-- `(((union z *)&k.i)->arr + 2 - 2)->b`: `arr + 2` is past one past
`arr` (C17 6.5.6p8). The inner path is rejected (an index after an
index), and the rejection propagates through the outer `->b`, which
starts no path anew: kept. -/
def restartB : Ast.Expr :=
  let kI := ex (.member (ex (.var (.global "k")) zTy) 1 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf kI) (pTy intTy)) true false) (pTy zTy)
  let arr := ex (.member (ex (.deref cast false) zTy) 1 1) sArr1
  let decay := rv (.conv .arrayDecay arr false false) (pTy sTy)
  let up := rv (.ptrAdd decay (rv (.intConst 2) intTy) 2 false) (pTy sTy)
  let down := rv (.ptrAdd up (rv (.intConst 2) intTy) 2 true) (pTy sTy)
  ex (.member (ex (.deref down false) sTy) 0 1) ucharTy

theorem restart_after_index_lvRepr : lvRepr restartB = true := by decide +kernel
theorem restart_after_index_repr : MemberRepr zMem 0 1 restartB = true := by decide +kernel
/-- The rejected inner path propagates through the outer `->b`: no path
at all, so the flag does not depend on `k`'s declared type. -/
theorem restart_after_index_path : memberPath restartB = none := by decide +kernel

/-- `union q { int j; char d; }`, laid out as `union w`'s first two
members, and a declared `union w g2`. -/
def qComp : Composite :=
  { tag := some "q", isUnion := true,
    members := #[{ name := some "j", type := intTy, offset := 0, align := 4 },
      { name := some "d", type := charTy, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def qTy : QualType := .mk (.composite 2) {} none
def w2Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[wComp, pairComp, qComp], enums := #[], type := wTy })
    4 4 (.object true) .unit none false)

/-- `((union q *)&g2.i)->d`: no `union q` is there (C17 6.5.2.3p4),
though `union w`'s member 1 is a `char` at offset 0: kept. -/
def otherUnion : Ast.Expr :=
  let gI2 := ex (.member (ex (.var (.global "g2")) wTy) 0 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI2) (pTy intTy)) true false) (pTy qTy)
  ex (.member (ex (.deref cast false) qTy) 2 1) charTy

theorem other_union_lvRepr : lvRepr otherUnion = true := by decide +kernel
theorem other_union_repr : MemberRepr w2Mem 0 0 otherUnion = true := by decide +kernel

/-! ### Round 3: two indices, and roots the syntax does not tie to an object -/

/-- `union m2 { int i; unsigned char a[2][2]; }`, declared as `g3`. -/
def row2 : QualType := .mk (.array ucharTy (.fixed 2)) {} none
def a22 : QualType := .mk (.array row2 (.fixed 2)) {} none
def m2Comp : Composite :=
  { tag := some "m2", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "a", type := a22, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def m2Ty : QualType := .mk (.composite 0) {} none
def m2Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[m2Comp], enums := #[], type := m2Ty })
    4 4 (.object true) .unit none false)

/-- `((union m2 *)&g3.i)->a[j][k]`. -/
def a2E (j k : Int) : Ast.Expr :=
  let gI := ex (.member (ex (.var (.global "g3")) m2Ty) 0 0) intTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false) (pTy m2Ty)
  let arr := ex (.member (ex (.deref cast false) m2Ty) 0 1) a22
  let rowP := rv (.ptrAdd (rv (.conv .arrayDecay arr false false) (pTy row2)) (rv (.intConst j) intTy) 2 false) (pTy row2)
  let row := ex (.deref rowP true) row2
  let elP := rv (.ptrAdd (rv (.conv .arrayDecay row false false) (pTy ucharTy)) (rv (.intConst k) intTy) 1 false) (pTy ucharTy)
  ex (.deref elP true) ucharTy

/-- `a[0][2]`, past row `a[0]` (C17 6.5.6p8), at `a[1][0]`'s byte: a path
with two element steps keeps the flag. -/
theorem two_index_repr : MemberRepr m2Mem 0 2 (a2E 0 2) = true := by decide +kernel
/-- So does the in-bounds `a[1][0]`: an interim completeness limit. -/
theorem two_index_in_bounds_repr : MemberRepr m2Mem 0 2 (a2E 1 0) = true := by decide +kernel

/-- `((union u *)(&g.c + 2 - 2))->c`: `&g.c + 2` is past one past `g.c`
(C17 6.5.6p8): pointer arithmetic is no `ptrRoot`. -/
def arithRoot : Ast.Expr :=
  let up := rv (.ptrAdd (rv (.addrOf SemTestsCharMember.gMemberC) (pTy charTy)) (rv (.intConst 2) intTy) 1 false) (pTy charTy)
  let down := rv (.ptrAdd up (rv (.intConst 2) intTy) 1 true) (pTy charTy)
  let cast := rv (.conv .pointerToPointer down true false) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem arith_root_lvRepr : lvRepr arithRoot = true := by decide +kernel
theorem arith_root_repr : MemberRepr unionObj 0 0 arithRoot = true := by decide +kernel

/-- `((union w *)&((struct fake *)&g2.i)->first)->c` in the declared
`union w g2`, `struct fake { char first; }` (C17 6.5.2.3p4: no `struct
fake` is there): the address of a flagged lvalue is no `ptrRoot`. -/
def fakeComp : Composite :=
  { tag := some "fake", isUnion := false,
    members := #[{ name := some "first", type := charTy, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }
def fakeTy : QualType := .mk (.composite 3) {} none
def w3Mem : Mem :=
  mem1 (blk0 (.declared { target := T, unit := 0, comps := #[wComp, pairComp, qComp, fakeComp], enums := #[], type := wTy })
    4 4 (.object true) .unit none false)
def fakeRoot : Ast.Expr :=
  let gI2 := ex (.member (ex (.var (.global "g2")) wTy) 0 0) intTy
  let toFake := rv (.conv .pointerToPointer (rv (.addrOf gI2) (pTy intTy)) true false) (pTy fakeTy)
  let first := ex (.member (ex (.deref toFake false) fakeTy) 3 0) charTy
  let toW := rv (.conv .pointerToPointer (rv (.addrOf first) (pTy charTy)) true false) (pTy wTy)
  ex (.member (ex (.deref toW false) wTy) 0 1) charTy

theorem fake_root_lvRepr : lvRepr fakeRoot = true := by decide +kernel
theorem fake_root_repr : MemberRepr w3Mem 0 0 fakeRoot = true := by decide +kernel

/-- The direct decay `*((union v *)&h.i)->s.a` (`a[0]`) and `*&((union u
*)&g.i)->c` are cleared, as `h.s.a[0]` and `((union u *)&g.i)->c` are. -/
def hSA0 : Ast.Expr :=
  let mem := ex (.member hS 0 0) ucArr1
  ex (.deref (rv (.conv .arrayDecay mem false false) (pTy ucharTy)) true) ucharTy
theorem decay_member_repr : MemberRepr vMem 0 0 hSA0 = false := by decide +kernel
def derefAddrC : Ast.Expr := ex (.deref (rv (.addrOf backcastC) (pTy charTy)) true) charTy
theorem deref_addr_lvRepr : lvRepr derefAddrC = true := by decide +kernel
theorem deref_addr_repr : MemberRepr unionObj 0 0 derefAddrC = false := by decide +kernel

/-! ### The scalar leaf -/

/-- `((union u *)&g.i)->i`. -/
def backcastI : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 0) intTy

/-- At offset 1, inside the four-byte `i` but not at its start: kept. -/
theorem leaf_interior_repr : MemberRepr unionObj 0 1 backcastI = true := by decide +kernel
/-- At offset 0 it is cleared. -/
theorem leaf_start_repr : MemberRepr unionObj 0 0 backcastI = false := by decide +kernel

/-- The same designation of `i` typed `char`, a shape the frontend never
builds: it pins `pathAt`'s check of the access's type at the member's
start: kept. -/
def backcastIc : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (rv (.addrOf gI) (pTy intTy)) true false) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 0) charTy

theorem leaf_type_repr : MemberRepr unionObj 0 0 backcastIc = true := by decide +kernel

/-! ### Admitted: roots formed from a pointer read from an object (`c17-171` (c))

A pointer read from an object carries no evidence of how its value was
formed, so a path from it, or from the address or decay of a member
reached through it, is cleared however the value was formed, a
fictitious member designation (C17 6.5.2.3p4) included: more defined
than C17 (docs/C-SEMANTICS.md, `c17-171`, case (c)). These pin today's
behaviour, so subobject provenance changing it shows up here. The inline
form, `fake_root_repr` above, stays flagged. -/

def fTy : QualType := .mk (.composite 5) {} none
def aTy : QualType := .mk (.composite 6) {} none
def ldP (t : QualType) : Ast.Expr := rv (.conv .lvalue (ex (.var (.local "p")) (pTy t)) false false) (pTy t)

/-- `struct F { unsigned char b; } *p = (struct F *)&g.i;` then
`((union u *)&p->b)->c`. -/
def loadedAddrRoot : Ast.Expr :=
  let pb := ex (.member (ex (.deref (ldP fTy) false) fTy) 5 0) ucharTy
  let cast := rv (.conv .pointerToPointer (rv (.addrOf pb) (pTy ucharTy)) true false) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem loaded_addr_root_lvRepr : lvRepr loadedAddrRoot = true := by decide +kernel
theorem loaded_addr_root_repr : MemberRepr unionObj 0 0 loadedAddrRoot = false := by decide +kernel

/-- `struct A { unsigned char b[1]; } *p = (struct A *)&g.i;` then
`((union u *)p->b)->c`. -/
def loadedDecayRoot : Ast.Expr :=
  let pb := ex (.member (ex (.deref (ldP aTy) false) aTy) 6 0) ucArr1
  let cast := rv (.conv .pointerToPointer (rv (.conv .arrayDecay pb false false) (pTy ucharTy)) true false) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem loaded_decay_root_lvRepr : lvRepr loadedDecayRoot = true := by decide +kernel
theorem loaded_decay_root_repr : MemberRepr unionObj 0 0 loadedDecayRoot = false := by decide +kernel

/-- `unsigned char *p = &((struct F *)&g.i)->b;` then `((union u *)p)->c`:
the inline `fake_root` value, stored and read back. -/
def storedFakeRoot : Ast.Expr :=
  let cast := rv (.conv .pointerToPointer (ldP ucharTy) true false) (pTy uTy)
  ex (.member (ex (.deref cast false) uTy) 3 1) charTy

theorem stored_fake_root_lvRepr : lvRepr storedFakeRoot = true := by decide +kernel
theorem stored_fake_root_repr : MemberRepr unionObj 0 0 storedFakeRoot = false := by decide +kernel

end VerifiedCC.C.SemTestsMemberRepr
