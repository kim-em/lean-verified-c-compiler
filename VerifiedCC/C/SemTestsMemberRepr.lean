/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCharMember
import VerifiedCC.Frontend.MemberReprFacts

/-!
# Member accesses through a converted pointer (`C.MemberRepr`, #599 C1)

A member designation whose structure or union is reached through a
converted pointer is flagged by the syntax (`lvRepr`, `memberBaseCast`).
The access rules record `MemberRepr m b off e` instead, which drops the
flag where the block shows the member is there (decision 52's class C,
ledger 182 (a); docs/C-SEMANTICS.md, *Byte accesses through a member*,
`c17-171`):

* the expat shape, `((const struct ne *)enc)->type[i]` for a declared
  `struct ne { int minBytes; unsigned char type[256]; }`: an element of
  `type` is there, so the byte read is a member access
  (`expat_member_repr`), while a byte of `minBytes` reached the same way
  is not one of `type`'s elements and stays flagged (`expat_mismatch`);
* the union back-cast, `((union u *)&g.i)->c` for a declared `union u g`
  (C17 6.7.2.1p16 makes it designate `g.c`): not flagged
  (`backcast_member_repr`), so its byte read steps past a pending store to
  `g.i` (`backcast_pending_wide_ok`), as `g.c`'s does
  (`SemTestsCharMember.load_member_pending_wide_ok`);
* a raw dereference keeps `lvRepr`'s flag in the same block
  (`raw_deref_repr`);
* in `malloc`ed storage, with no declared type, the member designation is
  not flagged (`untyped_member_repr`).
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

/-- `((g.i = 2) != 0) + ((union u *)&g.i)->c`'s read: with the store to
`g.i` pending, the byte read through `c` does not clash with it and steps. -/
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

theorem untyped_member_repr : MemberRepr heapMem 0 0 backcastC = false :=
  Frontend.MemberReprFacts.MemberRepr_untyped rfl rfl (by decide)

end VerifiedCC.C.SemTestsMemberRepr
