/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Pure

/-!
# Reading an element of a named array

The frontend gives `a[k]`, for a named array `a` of fixed length, as
`*(a + k)`: the decay of `a` to a pointer to its first element, pointer
arithmetic of `k` elements, and the read of the integer there. Its
value (`pureVal`) is that of the integer at byte offset `k * sz` of
`a`'s block (`cellValAt`), when the block passes the decay's check
(`DecayOK`, at `decayExtent`'s size and alignment), the offset is within
the object, and the lvalue designates no `volatile` object (`volFree`).
The parts, each generic:

* `decayExtent_arrayVar`, `arrayExtent_int`: the extent the decay of a
  variable of array type checks, no bytes at the array's alignment, and
  for an array of integers its length times the element's size, at the
  element's alignment;
* `ptrVal_decay`, `ptrVal_ptrAdd`: the decayed pointer, and the pointer
  `k` elements on;
* `pureVal_derefInt`: the read through the pointer;
* `volFree_globalElem`: an element of a global array whose declaration
  and element type are not `volatile`;
* `pureVal_globalElem`: the read of `a[k]` for a global array `a`,
  all together;
* `cellValAt_oneByte`: a one-byte read of an integer byte.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- **The extent the decay of a variable of array type checks**: no
bytes, at least as aligned as its declared alignment and the array's
(`arrayExtent`), for an array of a size known at compile time. -/
theorem decayExtent_arrayVar {L : Linked} {a : Act} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos}
    (hrt : runtimeArray t.ty = false) :
    decayExtent L a m (.mk (.var r) t .lvalue l) =
      (0, max t.quals.align (arrayExtent L.target (L.prog a.unit) t.ty).2) := by
  simp [decayExtent, Ast.Expr.ty, hrt]

/-- **The extent of an array of `n` integers** of size `sz` and
alignment `al`. -/
theorem arrayExtent_int {T : Target} {P : Program} {k : IntKind} {q : Quals} {an : Option String} {n sz al : Nat}
    (hs : objSize T P.composites P.enums (.int k) = some sz) (ha : objAlign T P.composites P.enums (.int k) = some al) :
    arrayExtent T P (.array (.mk (.int k) q an) (.fixed n)) = (n * sz, max q.align al) := by
  simp [arrayExtent, rowSize, rowAlign, hs, ha]

section
variable {X : Ctx} {m : Mem}

/-- **The decay of a named array** of a size known at compile time: the
start of its block, when the block passes the decay's check. -/
theorem ptrVal_decay {r : VarRef} {t : QualType} {l : SrcPos} {f₁ f₂ : Bool} {rp} {pt : QualType} {cat : ValueCat}
    {l' : SrcPos} {b : BlockId} {blk : Block} (hrt : runtimeArray t.ty = false) (hb : refBlock X r = some b)
    (hblk : m.blocks b = some blk)
    (hok : DecayOK blk (decayExtent X.L X.act m (.mk (.var r) t .lvalue l)).1
      (decayExtent X.L X.act m (.mk (.var r) t .lvalue l)).2) :
    ptrVal X m (.mk (.conv .arrayDecay (.mk (.var r) t .lvalue l) f₁ f₂ rp) pt cat l') = some (.blk b 0 .whole) := by
  simp only [ptrVal, decayPtr, hrt, hb, hblk]
  simp [hok]

/-- **Pointer arithmetic of `k` elements of `sz` bytes** from offset
`off` of a live object, within it. -/
theorem ptrVal_ptrAdd {p i : Ast.Expr} {sz : Nat} {pt : QualType} {cat : ValueCat} {l : SrcPos} {b : BlockId}
    {off : Nat} {k : Int} {blk : Block} (hp : ptrVal X m p = some (.blk b off .whole)) (hi : pureVal X m i = some k)
    (hblk : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true) (hoff : off ≤ blk.size)
    (h0 : 0 ≤ k) (hle : (off : Int) + k * sz ≤ blk.size) :
    ptrVal X m (.mk (.ptrAdd p i sz false) pt cat l) = some (.blk b ((off : Int) + k * sz).toNat .whole) := by
  have h0' : 0 ≤ (off : Int) + k * sz := by have := Int.mul_nonneg h0 (Int.natCast_nonneg sz); omega
  simp only [ptrVal, hp, hi]
  simp [addPtr, hblk, hal, hobj, hoff, h0', hle]

/-- **The read of an integer through a pointer** `*p`, of a type `t`
whose access is the chunk `.int n s` at alignment `al`. -/
theorem pureVal_derefInt {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {f₁ f₂ : Bool} {rp} {ty : QualType}
    {cat : ValueCat} {l' : SrcPos} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} (ht : intTy t = true)
    (hv : volFree X (.mk (.deref p sb) t .lvalue l) = true) (hp : ptrVal X m p = some (.blk b off .whole))
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) f₁ f₂ rp) ty cat l') = cellValAt m b off n s al := by
  rw [pureVal.eq_3]
  simp [ht, hv, hp, hacc]

/-- **An element of a global array is not `volatile`** when neither the
array's declaration in the unit nor its element type is. -/
theorem volFree_globalElem {P : Program} {g : GlobalVar} {s : String} {el : QualType} {len : ArrayLen}
    {q : Quals} {an : Option String} {t pt pt' et : QualType} {l l₁ l₂ l₃ : SrcPos} {f₁ f₂ sb : Bool} {rp} {i : Ast.Expr}
    {sz : Nat} (hu : X.L.units[X.act.unit]? = some P) (hg : P.globals.toList.find? (·.symbol == s) = some g)
    (hgt : g.type = .mk (.array el len) q an) (hq : q.volatile = false) (hel : el.quals.volatile = false) :
    volFree X (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp)
      pt .rvalue l₁) i sz false) pt' .rvalue l₂) sb) et .lvalue l₃) = true := by
  obtain ⟨_, _, _⟩ := el
  simp only [QualType.quals] at hel
  simp [volFree, namedObj, ptrObj, pendAcc, subscriptObj, hu, hg, hgt, QualType.quals, hq, hel]

/-- **A one-byte read** at offset `k` of a live object with no volatile
bit, the byte there an integer byte `x`. -/
theorem cellValAt_oneByte {b : BlockId} {blk : Block} {k : Nat} {s : Bool} {x : BitVec 8}
    (hblk : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true) (hk : k + 1 ≤ blk.size)
    (hvol : blockVolFree blk = true) (hx : blk.contents k = .int x) :
    cellValAt m b k 1 s 1 = some (intOfBytes s [x]) := by
  simp [cellValAt, hblk, ReadOK, BlkAligned, hal, hobj, hk, hvol, Mem.getBytes, hx, intsOf]
end

/-- **The read of `a[k]` for a global array `a`** of integers of `sz`
bytes (the frontend's `*(a + k)`), with `0 ≤ k` and the element within
the block: the integer at offset `k * sz` of `a`'s block. The premises
are the unit's declaration of `a` (for `volFree`), its block, which
passes the decay's check, and the element type's access. -/
theorem pureVal_globalElem {X : Ctx} {m : Mem} {P : Program} {g : GlobalVar} {s : String} {el : QualType}
    {len : ArrayLen} {q : Quals} {an : Option String} {t pt pt' ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ : SrcPos} {f₁ f₂ f₃ f₄ sb : Bool} {rp₂} {rp} {i : Ast.Expr} {sz : Nat} {b : BlockId} {blk : Block} {k : Int}
    {n : Nat} {sg : Bool} {al : Nat}
    (hu : X.L.units[X.act.unit]? = some P) (hg : P.globals.toList.find? (·.symbol == s) = some g)
    (hgt : g.type = .mk (.array el len) q an) (hq : q.volatile = false) (hel : el.quals.volatile = false)
    (hrt : runtimeArray t.ty = false) (hres : X.L.resolve X.act.unit s = some b) (hblk : m.blocks b = some blk)
    (hok : DecayOK blk (decayExtent X.L X.act m (.mk (.var (.global s none)) t .lvalue l)).1
      (decayExtent X.L X.act m (.mk (.var (.global s none)) t .lvalue l)).2)
    (hi : pureVal X m i = some k) (h0 : 0 ≤ k) (hle : k * sz ≤ blk.size)
    (hint : intTy el = true) (hacc : accessOf X.L.target (X.L.enums X.act.unit) el = some (.int n sg, al)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp₂) pt .rvalue l₁) i sz false) pt' .rvalue l₂) sb) el .lvalue l₃)
        f₃ f₄ rp) ty cat l₄) =
      cellValAt m b (k * sz).toNat n sg al := by
  have hd := ptrVal_decay (X := X) (m := m) (f₁ := f₁) (f₂ := f₂) (rp := rp₂) (pt := pt) (cat := .rvalue) (l' := l₁) hrt
    (r := .global s none) hres hblk hok
  have hp := ptrVal_ptrAdd (sz := sz) (pt := pt') (cat := .rvalue) (l := l₂) hd hi hblk hok.1 hok.2.1
    (Nat.zero_le _) h0 (by simpa using hle)
  rw [pureVal_derefInt hint (volFree_globalElem hu hg hgt hq hel) hp hacc]
  simp
end VerifiedCC.Logic
