/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# The representation flag of a member access

The semantics marks a scalar access `Touch.repr` with `C.MemberRepr m b off e`:
`C.lvRepr e`, except that the flag of a member path (`C.memberPath`) is
cleared where the block's declared type is the path's first composite,
the block has its size, and the path ends at that offset at a scalar of
the access's type (`C.pathAt`), and where the block has no declared type,
none available, or no block is there. These are the facts the proofs use: `MemberRepr` never
flags an access `lvRepr` does not flag (`MemberRepr_le`), it is `lvRepr` on
any lvalue with no member path (`MemberRepr_of_no_path`), and it is
`false` on a member path in an untyped or unknown block
(`MemberRepr_untyped`, `MemberRepr_unknown`) and in the declared case
(`MemberRepr_declared`). It reads only the block's declared type and size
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

/-- On an lvalue with no member path, `MemberRepr` is `lvRepr`. -/
theorem MemberRepr_of_no_path {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr}
    (h : memberPath e = none) : MemberRepr m b off e = lvRepr e := by
  simp [MemberRepr, h]

/-- A member path in a block with no declared type is no representation
access. -/
theorem MemberRepr_untyped {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr} {blk : Block}
    {p : Nat × List (Option Nat)}
    (hb : m.blocks b = some blk) (ht : blk.ty = .untyped) (hd : memberPath e = some p) :
    MemberRepr m b off e = false := by
  simp [MemberRepr, hb, ht, hd]

/-- A member path in a block whose declared type is not available is no
representation access. -/
theorem MemberRepr_unknown {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr} {blk : Block}
    {p : Nat × List (Option Nat)}
    (hb : m.blocks b = some blk) (ht : blk.ty = .unknown) (hd : memberPath e = some p) :
    MemberRepr m b off e = false := by
  simp [MemberRepr, hb, ht, hd]

/-- A member path whose first composite is the block's whole declared
object, and which leads there to a scalar of the access's type at the
offset, is no representation access. -/
theorem MemberRepr_declared {m : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr} {blk : Block}
    {O : ObjType} {c : Nat} {s : List (Option Nat)}
    (hb : m.blocks b = some blk) (ht : blk.ty = .declared O) (hd : memberPath e = some (c, s))
    (hc : (O.type.ty == .composite c) = true) (hz : objSize O.target O.comps O.enums O.type.ty = some blk.size)
    (hn : s.count none ≤ 1) (hs : pathAt O.target O.comps O.enums O.type.ty off s e.ty.ty = true) :
    MemberRepr m b off e = false := by
  simp [MemberRepr, hb, ht, hd, hs, hz, hc, hn]

/-- What `MemberRepr` reads of a block: its declared type and its size. -/
def tyz (k : Block) : DeclTy × Nat := (k.ty, k.size)

/-- `MemberRepr` reads only the declared type and the size of the block. -/
theorem MemberRepr_congr {m m' : Mem} {b : BlockId} {off : Nat} {e : Ast.Expr}
    (h : (m.blocks b).map tyz = (m'.blocks b).map tyz) :
    MemberRepr m b off e = MemberRepr m' b off e := by
  unfold MemberRepr
  cases hb : m.blocks b <;> cases hb' : m'.blocks b <;> simp only [hb, hb', Option.map] at h ⊢
  · simp at h
  · simp at h
  · rename_i k k'
    simp only [Option.some.injEq, tyz, Prod.mk.injEq] at h
    rw [h.1, h.2]

/-- `SharedBytes` reads only the declared type and the size of the block. -/
theorem SharedBytes_congr {m m' : Mem} {b : BlockId} {off n : Nat}
    (h : (m.blocks b).map tyz = (m'.blocks b).map tyz) :
    SharedBytes m b off n = SharedBytes m' b off n := by
  unfold SharedBytes
  cases hb : m.blocks b <;> cases hb' : m'.blocks b <;> simp only [hb, hb', Option.map] at h ⊢
  · simp at h
  · simp at h
  · rename_i k k'
    simp only [Option.some.injEq, tyz, Prod.mk.injEq] at h
    rw [h.1, h.2]

/-- `touchKindAt` reads only the declared type and the size of the block. -/
theorem touchKindAt_congr {m m' : Mem} {b : BlockId} {off : Nat} {c : Chunk} {e : Ast.Expr}
    (h : (m.blocks b).map tyz = (m'.blocks b).map tyz) :
    touchKindAt m b off c e = touchKindAt m' b off c e := by
  simp only [touchKindAt, SharedBytes_congr h]

/-- `aggKindAt` reads only the declared type and the size of the block. -/
theorem aggKindAt_congr {m m' : Mem} {b : BlockId} {e : Ast.Expr} {off : Nat}
    (h : (m.blocks b).map tyz = (m'.blocks b).map tyz) :
    aggKindAt m b e off = aggKindAt m' b e off := by
  simp only [aggKindAt, SharedBytes_congr h]

/-- Updating a block with one of the same declared type and size keeps
every block's declared type and size. -/
theorem update_ty {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ht : tyz blk' = tyz blk) (b' : BlockId) :
    ((m.update b blk').blocks b').map tyz = (m.blocks b').map tyz := by
  simp only [Mem.update]
  split
  · subst b'; simp [hb, ht]
  · rfl

/-- Revealing an address keeps every block's declared type and size. -/
theorem reveal_ty {m m' : Mem} {b : BlockId} {a : Nat} (h : m.Reveal b m' a) (b' : BlockId) :
    (m.blocks b').map tyz = (m'.blocks b').map tyz := by
  cases h with
  | known => rfl
  | fresh hb _ _ _ => refine (update_ty hb ?_ b').symm; rfl

/-- Revealing a dead block's address keeps every block's declared type and size. -/
theorem revealDead_ty {m m' : Mem} {p : Ptr} (h : m.RevealDead p m') (b' : BlockId) :
    (m.blocks b').map tyz = (m'.blocks b').map tyz := by
  cases h with
  | known => rfl
  | fresh hb _ _ _ => refine (update_ty hb ?_ b').symm; rfl
  | none => rfl
  | other => rfl

/-- Revealing more addresses keeps every block's declared type and size. -/
theorem revealMore_ty {m m' : Mem} (h : m.RevealMore m') (b' : BlockId) :
    (m.blocks b').map tyz = (m'.blocks b').map tyz := by
  induction h with
  | refl => rfl
  | step hr _ ih => exact (reveal_ty hr b').trans ih
  | dead hr _ ih => exact (revealDead_ty hr b').trans ih

/-- Picking indeterminate bytes keeps every block's declared type and size. -/
theorem pickAt_ty {m m' : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : Mem.PickAt m b off xs m') (b' : BlockId) :
    (m.blocks b').map tyz = (m'.blocks b').map tyz := by
  cases h with
  | mk hb _ _ => refine (update_ty hb ?_ b').symm; rfl

end VerifiedCC.Frontend.MemberReprFacts
