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
(`MemberRepr_declared`). It reads only the block's declared type
(`MemberRepr_congr`), which a store, a reveal and a pick keep
(`update_ty`, `reveal_ty`, `revealMore_ty`, `pickAt_ty`).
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

/-- `MemberRepr` reads only the declared type of the block. -/
theorem MemberRepr_congr {m m' : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr}
    (h : (m.blocks b).map Block.ty = (m'.blocks b).map Block.ty) :
    MemberRepr m b off e = MemberRepr m' b off e := by
  unfold MemberRepr
  cases hb : m.blocks b <;> cases hb' : m'.blocks b <;> simp_all

/-- Updating a block with one of the same declared type keeps every
block's declared type. -/
theorem update_ty {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ht : blk'.ty = blk.ty) (b' : BlockId) :
    ((m.update b blk').blocks b').map Block.ty = (m.blocks b').map Block.ty := by
  simp only [Mem.update]
  split
  · subst b'; simp [hb, ht]
  · rfl

/-- Revealing an address keeps every block's declared type. -/
theorem reveal_ty {m m' : Mem} {b : BlockId} {a : Nat} (h : m.Reveal b m' a) (b' : BlockId) :
    (m.blocks b').map Block.ty = (m'.blocks b').map Block.ty := by
  cases h with
  | known => rfl
  | fresh hb _ _ _ => refine (update_ty hb ?_ b').symm; rfl

/-- Revealing more addresses keeps every block's declared type. -/
theorem revealMore_ty {m m' : Mem} (h : m.RevealMore m') (b' : BlockId) :
    (m.blocks b').map Block.ty = (m'.blocks b').map Block.ty := by
  induction h with
  | refl => rfl
  | step hr _ ih => exact (reveal_ty hr b').trans ih

/-- Picking an indeterminate byte keeps every block's declared type. -/
theorem pickAt_ty {m m' : Mem} {b off : Nat} {x : BitVec 8} (h : Mem.PickAt m b off x m') (b' : BlockId) :
    (m.blocks b').map Block.ty = (m'.blocks b').map Block.ty := by
  cases h with
  | mk hb _ _ _ => refine (update_ty hb ?_ b').symm; rfl

end VerifiedCC.Frontend.MemberReprFacts
