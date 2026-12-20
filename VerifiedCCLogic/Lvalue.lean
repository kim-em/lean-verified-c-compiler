/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Pure

/-!
# Lvalues other than variables: locations, reads, `&` and pointer casts

`locVal` (`Pure`) gives the location an lvalue designates without
evaluating it against `C.Step`: a variable's block at offset 0, `*p` the
pointer `p` evaluates to, and the member `e.i` (and `p->i`, which the
frontend gives as `(*p).i`) the location of `e` moved by the member's
offset (`memberPtr`, C17 6.5.2.3p3, p4, 6.7.2.1p15, p16). `PE` evaluates
them step by step (`PE.mloc`, `PE.member`) and reads through them
(`PE.mload`, `PE.mpload`); `&e` is `e`'s location as a pointer value
(`PE.addrOf`, 6.5.3.2p3), and a conversion between object pointer types
leaves the value unchanged (`PE.pconv`, 6.3.2.3p2, p7) where `castPtr`'s
alignment check passes.

This module gives the equations the program proofs rewrite with:

* `memberPtr_blk`: the member's location from its offset in the
  composite table, within a live object;
* `locVal_var`, `locVal_deref`, `locVal_member`: the three lvalues;
* `pureVal_memberInt`, `ptrVal_memberPtr`: integer and pointer reads of
  a member;
* `ptrVal_addrOf`: `&e`;
* `castPtr_addsQuals`, `castPtr_aligned`, `ptrVal_pconv`: pointer
  conversions, adding qualifiers (6.3.2.3p2) or to a type the
  pointer is suitably aligned for (6.3.2.3p7);
* `volFree_member`: a member of a non-`volatile` object, not declared
  `volatile` itself.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

section
variable {X : Ctx} {m : Mem}

/-- **The location of member `i`** of the composite of entry `c`, for an
object at offset `off` of a live object block with the whole composite
within it: `off` plus the member's offset (C17 6.7.2.1p15, p16). -/
theorem memberPtr_blk {c : CompositeId} {i : Nat} {b : BlockId} {off : Nat} {mb : Member} {sz : Nat}
    {blk : Block} (hmb : memberOf (X.L.comps X.act.unit) c i = some mb)
    (hsz : compSize (X.L.comps X.act.unit) c = some sz) (hle : mb.offset ≤ sz) (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hobj : blk.isObject = true) (hin : off + sz ≤ blk.size) :
    memberPtr X m c i (.blk b off) = some (.blk b (off + mb.offset)) := by
  simp [memberPtr, hmb, hsz, hle, addPtr_of_le hblk hal hobj hin]

/-- The location of a variable: its block, at offset 0. -/
theorem locVal_var {r : VarRef} {t : QualType} {l : SrcPos} {b : BlockId} (hb : refBlock X r = some b) :
    locVal X m (.mk (.var r) t .lvalue l) = some (.blk b 0) := by
  simp [locVal, hb]

/-- The location `*p` designates: the value of `p` (C17 6.5.3.2p4). -/
theorem locVal_deref {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} :
    locVal X m (.mk (.deref p sb) t .lvalue l) = ptrVal X m p := by
  simp [locVal]

/-- The location of `e.i`: `e`'s, moved to the member (C17 6.5.2.3p3). -/
theorem locVal_member {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} :
    locVal X m (.mk (.member e c i) t .lvalue l) = (locVal X m e).bind (memberPtr X m c i) := by
  simp only [locVal]
  cases locVal X m e <;> rfl

/-- **The integer read of a member** `e.i` (or `p->i`), of a type `t`
whose access is the chunk `.int n s` at alignment `al`. -/
theorem pureVal_memberInt {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} {f₁ f₂ : Bool}
    {ty : QualType} {cat : ValueCat} {l' : SrcPos} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat}
    (ht : intTy t = true) (hv : volFree X (.mk (.member e c i) t .lvalue l) = true)
    (hl : locVal X m (.mk (.member e c i) t .lvalue l) = some (.blk b off))
    (hacc : accessOf X.L.target t = some (.int n s, al)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) f₁ f₂) ty cat l') =
      cellValAt m b off n s al := by
  rw [pureVal.eq_4]
  simp [ht, hv, hl, hacc]

/-- **The pointer read of a member** `e.i` (or `p->i`), of a pointer type
`t` whose access is a pointer chunk at alignment `al`. -/
theorem ptrVal_memberPtr {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} {f₁ f₂ : Bool}
    {ty : QualType} {cat : ValueCat} {l' : SrcPos} {b : BlockId} {off al : Nat}
    (ht : ptrTy t = true) (hv : volFree X (.mk (.member e c i) t .lvalue l) = true)
    (hl : locVal X m (.mk (.member e c i) t .lvalue l) = some (.blk b off))
    (hacc : accessOf X.L.target t = some (.ptr, al)) :
    ptrVal X m (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) f₁ f₂) ty cat l') = ptrCellAt m b off al := by
  rw [ptrVal.eq_2]
  simp [ht, hv, hl, hacc]

/-- **`&e`** is `e`'s location (C17 6.5.3.2p3). -/
theorem ptrVal_addrOf {e : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos} :
    ptrVal X m (.mk (.addrOf e) ty cat l) = locVal X m e := by
  simp [ptrVal]

/-- A conversion that adds qualifiers to the pointee (C17 6.3.2.3p2:
`unsigned *` to `const unsigned *`) keeps the pointer. -/
theorem castPtr_addsQuals {q₀ q : QualType} {p : Ptr} (h : addsQuals (.pointer q₀) q = true) :
    castPtr X m (.pointer q₀) (.pointer q) p = some p := by
  simp [castPtr, h]

/-- A conversion to a pointer to `q` keeps a pointer into a live block
when its offset and the block's alignment are multiples of `q`'s
alignment (C17 6.3.2.3p7: the result is unspecified otherwise, which the
semantics makes undefined). -/
theorem castPtr_aligned {q₀ q : QualType} {b : BlockId} {off : Nat} {blk : Block} (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hoff : ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ off)
    (hba : ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ blk.align) :
    castPtr X m (.pointer q₀) (.pointer q) (.blk b off) = some (.blk b off) := by
  simp only [castPtr]
  split <;> simp [hblk, hal, hoff, hba]

/-- **A conversion between object pointer types**: the pointer `castPtr`
keeps. -/
theorem ptrVal_pconv {e : Ast.Expr} {f₁ f₂ : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {p : Ptr}
    (hp : ptrVal X m e = some p) :
    ptrVal X m (.mk (.conv .pointerToPointer e f₁ f₂) ty cat l) = castPtr X m e.ty.ty ty.ty p := by
  simp [ptrVal, hp]

/-- **A member of a non-`volatile` object is not `volatile`** when the
member's own type is not (C17 6.5.2.3p3: the member's type has the
qualifiers of both). -/
theorem volFree_member {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos}
    (he : volFree X e = true)
    (hm : ∀ mb, memberOf (X.L.comps X.act.unit) c i = some mb → mb.type.quals.volatile = false) :
    volFree X (.mk (.member e c i) t .lvalue l) = true := by
  unfold volFree at he ⊢
  cases hn : namedObj X e with
  | none => simp [namedObj, hn]
  | some o =>
    obtain ⟨ty, v, pk, lc⟩ := o
    rw [hn] at he
    cases hd : (X.L.comps X.act.unit)[c]? with
    | none => simp [namedObj, hn, hd]
    | some d =>
      cases hmi : d.members[i]? with
      | none => simp [namedObj, hn, hd, hmi]
      | some mb =>
        have := hm mb (by simp [memberOf, hd, hmi])
        simp_all [namedObj]
end

end VerifiedCC.Logic
