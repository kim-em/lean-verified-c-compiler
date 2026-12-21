/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# The representation flag of a member access

The semantics marks an access `Touch.repr` with `C.MemberRepr m b off e`:
`C.lvRepr e`, except that a member designation (`C.memberDesig`) is not a
representation access where the block's declared type has a scalar
subobject of the access's type at that offset (`C.scalarAt`), or where the
block has no declared type or none available. These are the facts the
proofs use: `MemberRepr` never flags an access `lvRepr` does not flag
(`MemberRepr_le`), it is `lvRepr` on any lvalue that is no member
designation (`MemberRepr_of_not_desig`), and it is `false` on a member
designation in an untyped or unknown block (`MemberRepr_untyped`,
`MemberRepr_unknown`) and where the declared type has the scalar there
(`MemberRepr_declared`).
-/

namespace VerifiedCC.Frontend.MemberReprFacts

open VerifiedCC.C LeanCFrontend

/-- `MemberRepr` flags only accesses `lvRepr` flags. -/
theorem MemberRepr_le {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr}
    (h : MemberRepr m b off e = true) : lvRepr e = true := by
  unfold MemberRepr at h
  exact (Bool.and_eq_true _ _ ▸ h).1

/-- On an lvalue that is no member designation, `MemberRepr` is `lvRepr`. -/
theorem MemberRepr_of_not_desig {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr}
    (h : memberDesig e = false) : MemberRepr m b off e = lvRepr e := by
  simp [MemberRepr, h]

/-- A member designation in a block with no declared type is no
representation access. -/
theorem MemberRepr_untyped {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr} {blk : Block}
    (hb : m.blocks b = some blk) (ht : blk.ty = .untyped) (hd : memberDesig e = true) :
    MemberRepr m b off e = false := by
  simp [MemberRepr, hb, ht, hd]

/-- A member designation in a block whose declared type is not available
is no representation access. -/
theorem MemberRepr_unknown {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr} {blk : Block}
    (hb : m.blocks b = some blk) (ht : blk.ty = .unknown) (hd : memberDesig e = true) :
    MemberRepr m b off e = false := by
  simp [MemberRepr, hb, ht, hd]

/-- A member designation in a block whose declared type has a scalar
subobject of the access's type at the offset is no representation
access. -/
theorem MemberRepr_declared {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr} {blk : Block}
    {O : ObjType} (hb : m.blocks b = some blk) (ht : blk.ty = .declared O)
    (hs : scalarAt O.target O.comps scalarAtFuel O.type.ty off e.ty.ty = true)
    (hd : memberDesig e = true) : MemberRepr m b off e = false := by
  simp [MemberRepr, hb, ht, hs, hd]

end VerifiedCC.Frontend.MemberReprFacts
