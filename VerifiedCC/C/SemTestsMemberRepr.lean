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
member path (`memberPath`) where the block's declared type has the
path's aggregate, and the path leads within bounds to a scalar of the
access's type at the offset (`aggAt`), or where the block has no declared
type (docs/C-SEMANTICS.md, *Byte accesses through a member*, `c17-171`).
These tests check the flag against particular block layouts:

* the expat shape, `((const struct ne *)enc)->type[i]` for a declared
  `struct ne { int minBytes; unsigned char type[256]; }`: cleared at
  elements 7 and 255 (`expat_member_repr`, `expat_last_element`), kept at
  a byte of `minBytes` (`expat_mismatch`);
* the union back-cast, `((union u *)&g.i)->c` for a declared `union u g`:
  cleared (`backcast_member_repr`), so a byte read with a pending store to
  `g.i` in its designator does not clash (`backcast_pending_wide_ok`, a
  `WriteClash` fixture);
* kept where the aggregate is absent, `((struct pt *)&g.i)->c` in the
  same `union u` (`absent_aggregate_repr`), for one past a scalar member,
  `*(&g.c + 1)` (`scalar_one_past_repr`), and for an element past its
  member array, `((union v *)&h.i)->s.a[1]`, whose bytes are `h.s.b`'s
  (`element_past_array_repr`; `h.s.a[0]` and `h.s.b` are cleared,
  `element_in_array_member_repr`, `next_member_repr`), and for an index
  after an index, `*(((union v *)&h.i)->s.a + 2 - 2)` (`nested_index_repr`);
* a raw dereference keeps `lvRepr`'s flag (`raw_deref_repr`);
* in `malloc`ed storage, with no declared type, the flag is cleared
  (`untyped_member_repr`).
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

/-- `((const struct ne *)enc)->type[i]`, `enc` a `const void *`. -/
def expatE : Ast.Expr :=
  let enc := rv (.var (.local "enc")) (pTy (.mk .void { const := true } none))
  let cast := rv (.conv .pointerToPointer enc true false) (pTy (.mk (.composite 0) { const := true } none))
  let mem := ex (.member (ex (.deref cast false) neTy) 0 1) neArrTy
  let decay := rv (.conv .arrayDecay mem false false) (pTy ucharTy)
  ex (.deref (rv (.ptrAdd decay (rv (.var (.local "i")) intTy) 1 false) (pTy ucharTy)) true) ucharTy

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
    Red X (.op (.conv .lvalue backcastC false false) intTy [.loc (.blk 0 0) [⟨true, 0, 0, 4, false, false, false, .plain⟩]])
      unionObj (.val (.int 4) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 1, false, false, false, .plain⟩]) unionObj := by
  have h := Red.load (X := X) (e := backcastC) (cst := false) (fe := false) (ty := intTy)
    (fp := [⟨true, 0, 0, 4, false, false, false, .plain⟩]) rfl rfl (.ofLoad union_pun_low_byte (by simp)) ?_
  · rw [backcast_member_repr] at h; exact h
  · rw [backcast_member_repr]; unfold WriteClash Touch.Same; decide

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

end VerifiedCC.C.SemTestsMemberRepr
