/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Pure

/-!
# Lvalues other than variables: locations, reads, `&` and pointer casts

(Sketch; the definition is normative.) `locVal` (`Pure`) computes the runtime designator of an lvalue without
evaluating it against `C.Step`: a variable's block at offset 0, `*p` the
pointer `p` evaluates to (which, for a `p` whose evaluation is defined,
may be null or otherwise not designate an object: C17 6.5.3.2p3 permits
`&*p` then, p4 forbids the access; a pointer stored before its object's
lifetime ended is indeterminate under 6.2.4p2, but the model reads its
fragments back as the same `Ptr`, to a dead block), and
the member `e.i` (and `p->i`, which the frontend gives as `(*p).i`) the
location of `e` moved by the member's offset (`memberPtr`, C17
6.5.2.3p3, p4, 6.7.2.1p15, p16). Whether the designator can be accessed
is checked separately, by `memberPtr` for a member, by the read check
(`ReadOK`) for a load and by the slot check (`SlotAt`: `ReadOK` and a
writable block) for a store. The writable-block check is `Mem.Store`'s
runtime one: a store into a `const`-defined object through an lvalue of
unqualified type, `*(unsigned *)&x = 1` for `const unsigned x`, meets
the modifiable-lvalue constraint on the operand's type (C17 6.5.16p2)
and is undefined (6.7.3p6). `PE` evaluates them step by
step (`PE.dloc`, `PE.deref`, `PE.mloc`, `PE.member`) and reads through
them: an integer read of `*p` (`PE.dload`) or of a member (`PE.mload`),
and a pointer read of a member only, of an object or `void` pointer
type (`PE.mpload`; there is no pointer-valued read of `*p`, such as
`*pp` for `long **pp`, nor of a function pointer member, whose access
chunk is `.fnPtr`). `&e` is `e`'s location as a pointer value
(`PE.addrOf`, 6.5.3.2p3), when `locVal` computes it (not for
`&s.a[0]`, whose subscript needs the decay of the member array `s.a`,
which `decayPtr` does not cover), and a conversion between object pointer types,
to and from `void *` included (6.3.2.3p1), that the frontend elaborates
as `.conv .pointerToPointer` leaves the value unchanged (`PE.pconv`;
keeping the same `Ptr` is the model's choice of a converted value that
meets 6.3.2.3p2 and p7's guarantees) in the cases `castPtr`
supports. An identity cast (`(unsigned *)p` for `unsigned *p`, kept by
6.5.4p5 and 6.3p2) is elaborated as `.conv .cast` and keeps the value
too (`ptrVal_cast`, `Pure.lean`: `PE.pcast`, `castSameB`).

This module gives the equations the program proofs rewrite with:

* `memberPtr_blk`: the member's location from its offset in the
  composite table, within a live object;
* `locVal_var`, `locVal_deref`, `locVal_member`: the three lvalues;
* `pureVal_memberInt`, `ptrVal_memberPtr`: integer and pointer reads of
  a member, the first of integer bytes only, the second of the eight
  fragments of one stored pointer only (`ptrCellAt`: zero bytes, such as
  `{0}` leaves in the omitted member `p` of
  `struct S { int n; int *p; } s = {0};`, are not covered);
* `ptrVal_addrOf`: `&e`;
* `castPtr_addsQuals`, `castPtr_aligned`, `ptrVal_pconv`: pointer
  conversions, adding qualifiers (6.3.2.3p2) or to a type the
  pointer is suitably aligned for (6.3.2.3p7);
* `volFree_member`: `volFree` (the `namedObj` check) carries from `e` to
  `e.i` when the member is not declared `volatile`; this is not the C
  qualifier of the lvalue (a member reached through a pointer to a
  `volatile` structure is `volatile`, 6.5.2.3p4, which the reads check
  instead: `intTy`/`ptrTy` check the lvalue's AST type for the
  qualifier, 6.5.2.3p3, p4, and `ReadOK` asks a block with no recorded
  `volatile` ranges at all, so a read of a non-`volatile` member of a
  block with a `volatile` member elsewhere is declined too).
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
    memberPtr X m c i (.blk b off .whole) = some (.blk b (off + mb.offset) .whole) := by
  simp [memberPtr, hmb, hsz, hle, addPtr_of_le hblk hal hobj hin]

/-- The location of a variable: its block, at offset 0. -/
theorem locVal_var {r : VarRef} {t : QualType} {l : SrcPos} {b : BlockId} (hb : refBlock X r = some b) :
    locVal X m (.mk (.var r) t .lvalue l) = some (.blk b 0 .whole) := by
  simp [locVal, hb]

/-- The designator `*p` computes: the value of `p` (`Red.deref`), which
need not designate an object (it may be null, as in `&*p`, which C17
6.5.3.2p3 permits; p4 forbids the access); the reads and stores check
access separately. -/
theorem locVal_deref {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} :
    locVal X m (.mk (.deref p sb) t .lvalue l) = ptrVal X m p := by
  simp [locVal]

/-- The location of `e.i`: `e`'s, moved to the member (C17 6.5.2.3p3). -/
theorem locVal_member {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} :
    locVal X m (.mk (.member e c i) t .lvalue l) = (locVal X m e).bind (memberPtr X m c i) := by
  simp only [locVal]
  cases locVal X m e <;> rfl

/-- **The integer read of a member** `e.i` (or `p->i`), of a type `t`
whose access is the chunk `.int n s` at alignment `al`: `cellValAt`,
defined only when those `n` bytes are integer bytes (not, for example,
after a pointer was stored into an overlapping union member, C17
6.5.2.3p3, footnote 97). (Sketch; the definition is normative.) -/
theorem pureVal_memberInt {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} {f₁ f₂ : Bool} {rp}
    {ty : QualType} {cat : ValueCat} {l' : SrcPos} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat}
    (ht : intTy t = true) (hv : volFree X (.mk (.member e c i) t .lvalue l) = true)
    (hl : locVal X m (.mk (.member e c i) t .lvalue l) = some (.blk b off .whole))
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) f₁ f₂ rp) ty cat l') =
      cellValAt m b off n s al := by
  rw [pureVal.eq_4]
  simp [ht, hv, hl, hacc]

/-- **The pointer read of a member** `e.i` (or `p->i`), of a pointer type
`t` whose access is a pointer chunk at alignment `al`: `ptrCellAt`,
defined only when the eight bytes are the fragments of one stored
pointer. Zero integer bytes (the omitted member `p` of
`struct S { int n; int *p; } s = {0};`, null under C17 6.7.9p10, p21)
are not covered: `C.Step` reads them by
`Mem.Decode.ptrInts`, which also changes the memory (`ambNext`). (Sketch; the definition is normative.) -/
theorem ptrVal_memberPtr {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} {f₁ f₂ : Bool} {rp}
    {ty : QualType} {cat : ValueCat} {l' : SrcPos} {b : BlockId} {off al : Nat}
    (ht : ptrTy t = true) (hv : volFree X (.mk (.member e c i) t .lvalue l) = true)
    (hl : locVal X m (.mk (.member e c i) t .lvalue l) = some (.blk b off .whole))
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, al)) :
    ptrVal X m (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) f₁ f₂ rp) ty cat l') = ptrCellAt m b off al := by
  rw [ptrVal.eq_2]
  simp [ht, hv, hl, hacc]

/-- **`&e`** is `e`'s location (C17 6.5.3.2p3), `none` where `locVal`
computes no designator for `e` (`&s.a[0]`: no decay of a member array). (Sketch; the definition is normative.) -/
theorem ptrVal_addrOf {e : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos} :
    ptrVal X m (.mk (.addrOf e) ty cat l) = locVal X m e := by
  simp [ptrVal]

/-- A conversion that adds qualifiers to the pointee (C17 6.3.2.3p2:
`unsigned *` to `const unsigned *`) keeps the pointer. -/
theorem castPtr_addsQuals {q₀ q : QualType} {p : Ptr} (h : addsQuals (.pointer q₀) q = true) :
    castPtr X m (.pointer q₀) (.pointer q) p = some p := by
  simp [castPtr, h]

/-- A conversion to a pointer to `q` keeps a block pointer of a live block
when its offset is a multiple of the alignment `ptrAlign` gives for `q`
and the block is aligned to it (`BlkAligned`: by its recorded alignment
or its fixed address, as a block `malloc` gives is). These are
sufficient conditions, not C's: a pointer can be aligned for `q` in
every placement with neither (a placement forced by other constraints),
which this lemma does not cover. Where an explicit cast does more than add qualifiers, a
misaligned result is undefined (C17 6.3.2.3p7), at the conversion
itself; a conversion that only adds qualifiers keeps any pointer,
misaligned or not (6.3.2.3p2, `castPtr_addsQuals`), and so does the
implicit removal of a qualifier the frontend makes for an operand of a
comparison (`p == q` for `int *p`, `const int *q`: `Red.convQualImplicit`,
6.5.9p2, p6). This theorem covers that conversion too where its premises
hold; a misaligned pointer there, which `Red.convQualImplicit` keeps, is
not covered. (Sketch; the definition is normative.) -/
theorem castPtr_aligned {q₀ q : QualType} {b : BlockId} {off : Nat} {blk : Block} (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hoff : ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ off)
    (hba : BlkAligned blk (ptrAlign X.L.target (X.L.prog X.act.unit) q)) :
    castPtr X m (.pointer q₀) (.pointer q) (.blk b off .whole) = some (.blk b off .whole) := by
  simp only [castPtr]
  split <;> simp [hblk, hal, hoff, hba]

/-- **A conversion between object pointer types** (to and from `void *`
included, C17 6.3.2.3p1) that the frontend elaborates as
`.conv .pointerToPointer`: the pointer `castPtr` keeps. An
identity cast, such as `(unsigned *)p` for `unsigned *p`, is elaborated
as `.conv .cast` instead (`ptrVal_cast`). -/
theorem ptrVal_pconv {e : Ast.Expr} {f₁ f₂ : Bool} {rp} {ty : QualType} {cat : ValueCat} {l : SrcPos} {p : Ptr}
    (hp : ptrVal X m e = some p) :
    ptrVal X m (.mk (.conv .pointerToPointer e f₁ f₂ rp) ty cat l) = castPtr X m e.ty.ty ty.ty p := by
  simp [ptrVal, hp]

/-- **`volFree` carries to a member**: if `volFree X e` holds and member `i`
is not declared `volatile`, then `volFree` holds for `e.i`. `volFree` is
the `namedObj` check, which finds the object only through named
variables: this does not prove the C lvalue type unqualified (for
`volatile struct S *p`, `p->x` is `volatile` under C17 6.5.2.3p4 even
though this lemma applies); the reads check that through `intTy`/`ptrTy`
of the lvalue's AST type (C17 6.5.2.3p3, p4) and `ReadOK`, which asks a
block with no recorded `volatile` ranges at all (not only none in the
range read). -/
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
