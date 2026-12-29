/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Frame

/-!
# Arrays of integers outside the frame

`IntsAt m b off n sg len f`: block `b` of `m`, below `m.next`, is a live
object holding `len` integers of `n` bytes, signed if `sg`, from byte
`off`, element `i` (`f i`) at `off + n * i`, each aligned to `n`. A call's frame
keeps the caller's blocks (`Fr`, through `Chain.blocks_lt`), so such a
predicate of the caller's memory holds in the call's (`IntsAt.ofFr`).

* `pv_ptrIdx`: `p[i]` for a pointer `p` to the start of such a region and
  an index of value `k < len` reads `f k` (`pv_ptrIdxI` for an index
  `0 ≤ k < len`
  given as an `Int`), the element read of a non-volatile integer type
  (`intTy t`, which excludes a volatile-qualified lvalue type), no named
  designation of the access volatile (`volFree`: true when `namedObj`
  finds none), with the region's access layout (`accessOf` giving
  `.int n sg`).
* `pv_globIdx`: `a[i]` for a global array `a` whose block holds such
  integers from its start reads `f k` (`pv_globIdxI`), for `k` below the
  `IntsAt` region's length `N` (the modelled block region; the
  declaration's own length is not compared with it).
* `ptrVal_ptrAddC`, `pv_ptrIdxC`: `p + k` and `p[i]` for a `p` whose
  value's literal (`litC`) is a whole-object block pointer
  (`.blk b off .whole`: a block pointer itself, or an ambiguity committed
  to its upper block, `addPtr_litC`), forward only: `k ≥ 0` up to one past
  the block, and a read index below the `IntsAt` region's length.

`bomega` decides the linear facts about block numbers these need
(`TrackerTheorems/Logic/Keeps.lean`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **Block `b` holds `len` integers `f i` from byte `off`** (module
documentation). -/
structure IntsAt (m : Mem) (b : BlockId) (off n : Nat) (sg : Bool) (len : Nat) (f : Nat → Int) : Prop where
  lt : b < m.next
  blk : ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ off + n * len ≤ blk.size
  val : ∀ i, i < len → cellValAt m b (off + n * i) n sg n = some (f i)

theorem IntsAt.of_blocks {m m' : Mem} {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int}
    (h : IntsAt m b off n sg len f) (hn : m.next ≤ m'.next) (he : m'.blocks b = m.blocks b) :
    IntsAt m' b off n sg len f := by
  obtain ⟨hlt, ⟨blk, hb, hr⟩, hc⟩ := h
  exact ⟨by bomega, ⟨blk, he.trans hb, hr⟩, fun i hi => by rw [cellValAt_eqB he]; exact hc i hi⟩

/-- **The caller's arrays in the call's frame.** -/
theorem IntsAt.ofFr {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB heap L m₀ A S M) {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int}
    (h : IntsAt m₀ b off n sg len f) : IntsAt M b off n sg len f :=
  h.of_blocks hF.base.chain.next_le (hF.base.chain.blocks_lt h.lt)

/-- A fact of the caller's block holding `IntsAt` (its alignment, say),
kept by the frame. -/
theorem IntsAt.blockOfFr {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB heap L m₀ A S M) {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int}
    (h : IntsAt m₀ b off n sg len f) {P : Block → Prop} (hP : ∀ blk, m₀.blocks b = some blk → P blk) :
    ∀ blk, M.blocks b = some blk → P blk := by
  rw [hF.base.chain.blocks_lt h.lt]; exact hP

/-- **The integers from element `j` on**, for a pointer moved past `j`
elements (`gi += m`). -/
theorem IntsAt.shift {m : Mem} {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int}
    (h : IntsAt m b off n sg len f) {j : Nat} (hj : j ≤ len) :
    IntsAt m b (off + n * j) n sg (len - j) (fun k => f (k + j)) := by
  obtain ⟨hlt, ⟨blk, hb, ha, ho, hs⟩, hc⟩ := h
  refine ⟨hlt, ⟨blk, hb, ha, ho, ?_⟩, fun i hi => ?_⟩
  · have : n * j + n * (len - j) = n * len := by rw [← Nat.mul_add, Nat.add_sub_cancel' hj]
    omega
  · have := hc (i + j) (by omega)
    rwa [show off + n * (i + j) = off + n * j + n * i by rw [Nat.mul_add]; omega] at this

/-- **A move by `y` elements within the integers**, to at most one past the
last (C17 6.5.6p8; `addPtr`). -/
theorem IntsAt.addPtr {m : Mem} {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int}
    (h : IntsAt m b off n sg len f) {y : Int} (h0 : 0 ≤ y) (hy : y ≤ len) (ps : PtrSub) :
    addPtr m (.blk b off ps) (y * n) = some (.blk b (((off : Int) + y * n).toNat) ps) := by
  obtain ⟨-, ⟨blk, hb, ha, ho, hs⟩, -⟩ := h
  have h1 : y * (n : Int) ≤ (len : Int) * n := Int.mul_le_mul_of_nonneg_right hy (Int.natCast_nonneg _)
  have h2 : 0 ≤ y * (n : Int) := Int.mul_nonneg h0 (Int.natCast_nonneg _)
  have h3 : ((n * len : Nat) : Int) = (len : Int) * n := by push_cast; rw [Int.mul_comm]
  simp only [VerifiedCC.Logic.addPtr, hb]
  exact ite_eq_left ⟨ha, ho, by omega, by omega, by omega⟩

section
variable {X : Ctx} {m : Mem}

/-- **`p[i]`**, `p` pointing at byte `off` of a block holding integers
from there, and `i` of value `k`, an element. -/
theorem pv_ptrIdx {p i : Ast.Expr} {sb : Bool} {pt t ty : QualType} {cat cat' : ValueCat} {l l' l'' : SrcPos}
    {f₁ f₂ : Bool} {rp} {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int} {k : Nat}
    (hp : ptrVal X m p = some (.blk b off .whole)) (hA : IntsAt m b off n sg len f)
    (hi : pureVal X m i = some (k : Int)) (hk : k < len) (ht : intTy t = true)
    (hv : volFree X (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') = true)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n sg, n)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') f₁ f₂ rp)
      ty cat' l'') = some (f k) := by
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hA
  have hle : n * k + n ≤ n * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
  have hkn : (k : Int) * (n : Int) = ((n * k : Nat) : Int) := by push_cast; rw [Int.mul_comm]
  generalize n * k = N at hle hkn
  generalize n * len = T at hle hsz
  have hpa := ptrVal_ptrAdd (sz := n) (pt := pt) (cat := cat) (l := l) hp hi hb hal hobj (by omega) (by omega)
    (by rw [hkn]; omega)
  rw [pureVal_derefInt ht hv hpa hacc]
  have e : ((off : Int) + (k : Int) * (n : Int)).toNat = off + n * k := by
    have : ((off : Int) + (k : Int) * (n : Int)) = ((off + n * k : Nat) : Int) := by push_cast; rw [Int.mul_comm]
    rw [this, Int.toNat_natCast]
  rw [e]; exact hc _ hk

/-- **`p[i]`**, `i` of an integer value `k`. -/
theorem pv_ptrIdxI {p i : Ast.Expr} {sb : Bool} {pt t ty : QualType} {cat cat' : ValueCat} {l l' l'' : SrcPos}
    {f₁ f₂ : Bool} {rp} {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int} {k : Int}
    (hp : ptrVal X m p = some (.blk b off .whole)) (hA : IntsAt m b off n sg len f)
    (hi : pureVal X m i = some k) (h0 : 0 ≤ k) (hk : k < len) (ht : intTy t = true)
    (hv : volFree X (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') = true)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n sg, n)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') f₁ f₂ rp)
      ty cat' l'') = some (f k.toNat) :=
  pv_ptrIdx hp hA (by rw [hi, Int.toNat_of_nonneg h0]) (by omega) ht hv hacc

/-- **`p + k` for a `p` whose literal is a whole-object block pointer**
(`ptrVal_ptrAdd` through `addPtr_litC`): `k` nonnegative, the result at
most one past the end of the block. -/
theorem ptrVal_ptrAddC {p i : Ast.Expr} {sz : Nat} {pt : QualType} {cat : ValueCat} {l : SrcPos} {q : Ptr}
    {b : BlockId} {off : Nat} {k : Int} {blk : Block} (hp : ptrVal X m p = some q)
    (hlit : litC m q = .blk b off .whole) (hi : pureVal X m i = some k)
    (hblk : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true) (hoff : off ≤ blk.size)
    (h0 : 0 ≤ k) (hle : (off : Int) + k * sz ≤ blk.size) :
    ptrVal X m (.mk (.ptrAdd p i sz false) pt cat l) = some (.blk b ((off : Int) + k * sz).toNat .whole) := by
  have h0' : 0 ≤ (off : Int) + k * sz := by have := Int.mul_nonneg h0 (Int.natCast_nonneg sz); omega
  simp only [ptrVal, hp, hi]
  rw [addPtr_litC, hlit]
  simp [addPtr, hblk, hal, hobj, hoff, h0', hle]

/-- **`p[i]` for a `p` whose literal is a whole-object block pointer**
(`pv_ptrIdx`'s twin): a nonnegative index strictly below the `IntsAt`
region's length. -/
theorem pv_ptrIdxC {p i : Ast.Expr} {sb : Bool} {pt t ty : QualType} {cat cat' : ValueCat} {l l' l'' : SrcPos}
    {f₁ f₂ : Bool} {rp} {q : Ptr} {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int} {k : Nat}
    (hp : ptrVal X m p = some q) (hlit : litC m q = .blk b off .whole) (hA : IntsAt m b off n sg len f)
    (hi : pureVal X m i = some (k : Int)) (hk : k < len) (ht : intTy t = true)
    (hv : volFree X (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') = true)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n sg, n)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') f₁ f₂ rp)
      ty cat' l'') = some (f k) := by
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hA
  have hle : n * k + n ≤ n * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
  have hkn : (k : Int) * (n : Int) = ((n * k : Nat) : Int) := by push_cast; rw [Int.mul_comm]
  generalize n * k = N at hle hkn
  generalize n * len = T at hle hsz
  have hpa := ptrVal_ptrAddC (sz := n) (pt := pt) (cat := cat) (l := l) hp hlit hi hb hal hobj (by omega) (by omega)
    (by rw [hkn]; omega)
  rw [pureVal_derefInt ht hv hpa hacc]
  have e : ((off : Int) + (k : Int) * (n : Int)).toNat = off + n * k := by
    have : ((off : Int) + (k : Int) * (n : Int)) = ((off + n * k : Nat) : Int) := by push_cast; rw [Int.mul_comm]
    rw [this, Int.toNat_natCast]
  rw [e]; exact hc _ hk

/-- **The decay of a named array of integers**, its alignment in
closed form (`max` of the qualifiers' and the element kind's), for
`pv_globIdx`'s `hd`: `rfl` there would leave `arrayExtent` unreduced. -/
theorem decay_intArr {L : Linked} {a : Act} {m : Mem} {r : VarRef} {k : IntKind} {q q' : Quals}
    {an an' : Option String} {n sz al : Nat} {l : SrcPos}
    (hs : objSize L.target (L.prog a.unit).composites (L.prog a.unit).enums (.int k) = some sz)
    (ha : objAlign L.target (L.prog a.unit).composites (L.prog a.unit).enums (.int k) = some al) :
    decayExtent L a m (.mk (.var r) (.mk (.array (.mk (.int k) q an) (.fixed n)) q' an') .lvalue l) =
      (0, max q'.align (max q.align al)) := by
  rw [decayExtent_arrayVar rfl]; simp only [QualType.ty, QualType.quals]; rw [arrayExtent_int hs ha]

/-- **`a[i]`** for a global array `a` of the unit, of `n`-byte integers,
whose block holds such integers from its start, and `i` of value `k`, an
element. `hd` gives the decay's extent, (`0`, its alignment `al`); `hal`
says the block is aligned to `al` (`BlkAligned`: its recorded alignment
a multiple of `al`, or a fixed address that `al` divides, as `DecayOK`
allows). -/
theorem pv_globIdx {P : Program} {g : GlobalVar} {s : String} {el : QualType} {len : ArrayLen} {q : Quals}
    {an : Option String} {t pt pt' ty : QualType} {cat : ValueCat} {l l₁ l₂ l₃ l₄ : SrcPos} {f₁ f₂ f₃ f₄ sb : Bool}
    {rp₂} {rp} {i : Ast.Expr} {b : BlockId} {k : Nat} {n : Nat} {sg : Bool} {al : Nat} {N : Nat} {f : Nat → Int}
    (hu : X.L.units[X.act.unit]? = some P) (hres : X.L.resolve X.act.unit s = some b) (hA : IntsAt m b 0 n sg N f)
    (hg : P.globals.toList.find? (·.symbol == s) = some g)
    (hgt : g.type = .mk (.array el len) q an) (hq : q.volatile = false) (hel : el.quals.volatile = false)
    (hrt : runtimeArray t.ty = false)
    (hd : decayExtent X.L X.act m (.mk (.var (.global s none)) t .lvalue l) = (0, al))
    (hal : ∀ blk, m.blocks b = some blk → BlkAligned blk al)
    (hi : pureVal X m i = some (k : Int)) (hk : k < N)
    (hint : intTy el = true) (hacc : accessOf X.L.target (X.L.enums X.act.unit) el = some (.int n sg, n)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp₂) pt .rvalue l₁) i n false) pt' .rvalue l₂) sb) el .lvalue l₃)
        f₃ f₄ rp) ty cat l₄) = some (f k) := by
  obtain ⟨-, ⟨blk, hb, hlive, hobj, hsz⟩, hc⟩ := hA
  have hle : n * k + n ≤ n * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
  have hkn : (k : Int) * (n : Int) = ((n * k : Nat) : Int) := by push_cast; rw [Int.mul_comm]
  rw [pureVal_globalElem (n := n) (sg := sg) (al := n) hu hg hgt hq hel hrt hres hb
    (by rw [hd]; exact ⟨hlive, hobj, Nat.zero_le _, hal blk hb⟩) hi (by omega) (by rw [hkn]; omega) hint hacc]
  rw [hkn, Int.toNat_natCast]
  have := hc _ hk; rwa [Nat.zero_add] at this

/-- **`a[i]`**, `i` of an integer value `k`. -/
theorem pv_globIdxI {P : Program} {g : GlobalVar} {s : String} {el : QualType} {len : ArrayLen} {q : Quals}
    {an : Option String} {t pt pt' ty : QualType} {cat : ValueCat} {l l₁ l₂ l₃ l₄ : SrcPos} {f₁ f₂ f₃ f₄ sb : Bool}
    {rp₂} {rp} {i : Ast.Expr} {b : BlockId} {k : Int} {n : Nat} {sg : Bool} {al : Nat} {N : Nat} {f : Nat → Int}
    (hu : X.L.units[X.act.unit]? = some P) (hres : X.L.resolve X.act.unit s = some b) (hA : IntsAt m b 0 n sg N f)
    (hg : P.globals.toList.find? (·.symbol == s) = some g)
    (hgt : g.type = .mk (.array el len) q an) (hq : q.volatile = false) (hel : el.quals.volatile = false)
    (hrt : runtimeArray t.ty = false)
    (hd : decayExtent X.L X.act m (.mk (.var (.global s none)) t .lvalue l) = (0, al))
    (hal : ∀ blk, m.blocks b = some blk → BlkAligned blk al)
    (hi : pureVal X m i = some k) (h0 : 0 ≤ k) (hk : k < N)
    (hint : intTy el = true) (hacc : accessOf X.L.target (X.L.enums X.act.unit) el = some (.int n sg, n)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp₂) pt .rvalue l₁) i n false) pt' .rvalue l₂) sb) el .lvalue l₃)
        f₃ f₄ rp) ty cat l₄) = some (f k.toNat) :=
  pv_globIdx (k := k.toNat) hu hres hA hg hgt hq hel hrt hd hal (by rw [hi, Int.toNat_of_nonneg h0]) (by omega) hint hacc

end

end VerifiedCC.Logic.VCG
