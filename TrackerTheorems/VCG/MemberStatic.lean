/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FreeFrame
import TrackerTheorems.VCG.ReachMember

/-!
# Members through a pointer static: `stats->f`

nauty.c keeps the caller's statistics block behind the static pointer
`stats` (nauty.c:132, `static TLS_ATTR statsblk *stats;`, `TLS_ATTR`
empty in the tracker's configuration, which does not define `USE_TLS`;
set at nauty.c:381 by `stats = stats_arg;`), and writes its members as
`stats->f = e;`, `++stats->f;` and `stats->f += e;`. The left operand's
shape is `member (deref (conv lvalue (var (global "stats"))))`. These
are its `AsgL`/`IncL`/`CpdL` premises `loc` and `vol`:

* `volFree_memberDerefVar`: no member of `*v` for a pointer variable
  `v` is found `volatile` by `namedObj`, which finds objects only
  through named variables, not through a pointer's value.
* `locVal_memberStatic`: the member's designator, when the static's
  cell holds a block pointer (`ptrv_static`, `locVal_memberDeref`), the
  member and the composite's size are in the unit's table, the
  member's offset is at most that size, and the whole composite fits
  from the pointer in a live object (`addPtr` by the size; a pointer
  one past its block, or into a dead block, fails it).
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- **A member of `*v`, for a variable `v`, is `volatile`-free** by the
`namedObj` check, whatever the variable, the member and the deref
flag: `namedObj` does not follow a pointer variable's value
(`ptrObj` has no case for a variable), so it finds no object. As for
`volFree_member`, this does not prove the lvalue's type unqualified;
the accesses check that through the lvalue's AST type. -/
theorem volFree_memberDerefVar {X : Ctx} (r : VarRef) {t t' dt t'' : QualType} {l l' l₀ l'' : SrcPos}
    {f₁ f₂ : Bool} {rp : List ConvKind} {cat : ValueCat} {sb : Bool} {c : CompositeId} {i : Nat} :
    volFree X (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) f₁ f₂ rp) t' cat l') sb)
      dt .lvalue l₀) c i) t'' .lvalue l'') = true := by
  simp [volFree, namedObj, ptrObj]

/-- **`sym->f`'s designator for a pointer static `sym`** whose cell
holds the block pointer `.blk b off s`: member `i` of the structure at
`off` in `b`, given the member `mb` and the composite's size `sz` from
the unit's table (`hmb`, `hsz`), `mb.offset ≤ sz` (`hle`), and the whole
composite within a live object from the pointer (`hadd`: `addPtr` by
`sz`, which fails for a pointer one past its block or into a dead
block, though the cell may still hold its bytes). The premise `hc` on
the static's cell is the caller's invariant. nauty.c:381
`stats = stats_arg;` copies the caller's argument into the cell; for
the tracked drivers (canonio.c and canon16.c, through `densenauty`)
that argument is the driver's own `&stats`, a block pointer to its
local `statsblk`, which stays live for the call. A general caller may
pass any `statsblk *`, and must establish `hc` and `hadd` itself. -/
theorem locVal_memberStatic {L : Linked} {A : Act} {M : Mem} {sym : String} {bS : BlockId}
    {t t' dt t'' : QualType} {l l' l₀ l'' : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {cat : ValueCat} {sb : Bool}
    {c : CompositeId} {i : Nat} {b : BlockId} {off : Nat} {s : PtrSub} {mb : Member} {sz : Nat}
    (hres : L.resolve A.unit sym = some bS) (ht : ptrTy t = true)
    (hd : declVol ⟨L, A⟩ (.global sym none) = false)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, 8))
    (hc : ptrCellAt M bS 0 8 = some (.blk b off s))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr M (.blk b off s) sz).isSome) :
    locVal ⟨L, A⟩ M (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global sym none)) t .lvalue l)
      f₁ f₂ rp) t' cat l') sb) dt .lvalue l₀) c i) t'' .lvalue l'') = some (.blk b (off + mb.offset) s) :=
  locVal_memberDeref (ptrv_static hres ht hd hacc hc) hmb hsz hle hadd

end VerifiedCC.Logic.VCG
