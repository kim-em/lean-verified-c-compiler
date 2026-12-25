/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Frame

/-!
# Arrays of integers outside the frame

`IntsAt m b off n sg xs`: block `b` of `m`, below `m.next`, is a live
object holding the integers `xs` of `n` bytes, signed if `sg`, from byte
`off`, element `i` at `off + n * i`, each aligned to `n`. A call's frame
keeps the caller's blocks (`Fr`, through `Chain.blocks_lt`), so such a
predicate of the caller's memory holds in the call's (`IntsAt.ofFr`).

* `pv_ptrIdx`: `p[i]` for a pointer `p` into such a block and an index
  of value `k` within it reads `xs.getD (j + k) 0`, `off = n * j`.
* `pv_globIdx`: `a[i]` for a global array `a` whose block holds `xs`
  from its start reads `xs.getD k 0`.

`bomega` decides the linear facts about block numbers these need
(`TrackerTheorems/Logic/Keeps.lean`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **Block `b` holds the integers `xs` from byte `off`** (module
documentation). -/
structure IntsAt (m : Mem) (b : BlockId) (off n : Nat) (sg : Bool) (xs : List Int) : Prop where
  lt : b < m.next
  blk : ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ off + n * xs.length ≤ blk.size
  val : ∀ i, i < xs.length → cellValAt m b (off + n * i) n sg n = some (xs.getD i 0)

theorem IntsAt.of_blocks {m m' : Mem} {b : BlockId} {off n : Nat} {sg : Bool} {xs : List Int}
    (h : IntsAt m b off n sg xs) (hn : m.next ≤ m'.next) (he : m'.blocks b = m.blocks b) :
    IntsAt m' b off n sg xs := by
  obtain ⟨hlt, ⟨blk, hb, hr⟩, hc⟩ := h
  exact ⟨by bomega, ⟨blk, he.trans hb, hr⟩, fun i hi => by rw [cellValAt_eqB he]; exact hc i hi⟩

/-- **The caller's arrays in the call's frame.** -/
theorem IntsAt.ofFr {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : Fr L m₀ A S M) {b : BlockId} {off n : Nat} {sg : Bool} {xs : List Int} (h : IntsAt m₀ b off n sg xs) :
    IntsAt M b off n sg xs :=
  h.of_blocks hF.base.chain.next_le (hF.base.chain.blocks_lt h.lt)

section
variable {X : Ctx} {m : Mem}

/-- **`p[i]`**, `p` pointing at element `j` of a block holding `xs` from
byte `off`, and `i` of value `k`, with `j + k` an element. -/
theorem pv_ptrIdx {p i : Ast.Expr} {sb : Bool} {pt t ty : QualType} {cat cat' : ValueCat} {l l' l'' : SrcPos}
    {f₁ f₂ : Bool} {rp} {b : BlockId} {off n : Nat} {sg : Bool} {xs : List Int} {j : Nat} {k : Int}
    (hA : IntsAt m b off n sg xs) (hp : ptrVal X m p = some (.blk b (off + n * j) .whole))
    (hi : pureVal X m i = some k) (h0 : 0 ≤ k) (hk : (j : Int) + k < xs.length) (ht : intTy t = true)
    (hv : volFree X (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') = true)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n sg, n)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd p i n false) pt cat l) sb) t .lvalue l') f₁ f₂ rp)
      ty cat' l'') = some (xs.getD (j + k.toNat) 0) := by
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hA
  have hjk : j + k.toNat < xs.length := by omega
  have hle : n * (j + k.toNat) + n ≤ n * xs.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjk
  have hkn : k * (n : Int) = ((n * k.toNat : Nat) : Int) := by
    push_cast; rw [Int.toNat_of_nonneg h0, Int.mul_comm]
  have hsum : n * (j + k.toNat) = n * j + n * k.toNat := Nat.mul_add _ _ _
  generalize hN : n * (j + k.toNat) = N at hle hsum
  generalize n * k.toNat = K at hkn hsum
  generalize n * xs.length = T at hle hsz
  have hpa := ptrVal_ptrAdd (sz := n) (pt := pt) (cat := cat) (l := l) hp hi hb hal hobj (by omega) h0
    (by rw [hkn]; omega)
  rw [pureVal_derefInt ht hv hpa hacc]
  have e : (((off + n * j : Nat) : Int) + k * (n : Int)).toNat = off + N := by rw [hkn]; omega
  rw [e]
  have hc' := hc _ hjk
  rw [hN] at hc'
  exact hc'

/-- **`a[i]`** for a global array `a` of the unit, of `n`-byte integers,
whose block holds `xs` from its start, and `i` of value `k` within it.
`hd` is the decay's extent, (`0`, its alignment), which divides the
block's (`DecayOK`). -/
theorem pv_globIdx {P : Program} {g : GlobalVar} {s : String} {el : QualType} {len : ArrayLen} {q : Quals}
    {an : Option String} {t pt pt' ty : QualType} {cat : ValueCat} {l l₁ l₂ l₃ l₄ : SrcPos} {f₁ f₂ f₃ f₄ sb : Bool}
    {rp₂} {rp} {i : Ast.Expr} {b : BlockId} {k : Int} {n : Nat} {sg : Bool} {al : Nat} {xs : List Int}
    (hu : X.L.units[X.act.unit]? = some P) (hg : P.globals.toList.find? (·.symbol == s) = some g)
    (hgt : g.type = .mk (.array el len) q an) (hq : q.volatile = false) (hel : el.quals.volatile = false)
    (hrt : runtimeArray t.ty = false) (hres : X.L.resolve X.act.unit s = some b) (hA : IntsAt m b 0 n sg xs)
    (hd : decayExtent X.L X.act m (.mk (.var (.global s none)) t .lvalue l) = (0, al))
    (hal : ∀ blk, m.blocks b = some blk → al ∣ blk.align)
    (hi : pureVal X m i = some k) (h0 : 0 ≤ k) (hk : k < xs.length)
    (hint : intTy el = true) (hacc : accessOf X.L.target (X.L.enums X.act.unit) el = some (.int n sg, n)) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp₂) pt .rvalue l₁) i n false) pt' .rvalue l₂) sb) el .lvalue l₃)
        f₃ f₄ rp) ty cat l₄) = some (xs.getD k.toNat 0) := by
  obtain ⟨-, ⟨blk, hb, hlive, hobj, hsz⟩, hc⟩ := hA
  have hkn : k.toNat < xs.length := by omega
  have hle : n * k.toNat + n ≤ n * xs.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkn
  rw [pureVal_globalElem (n := n) (sg := sg) (al := n) hu hg hgt hq hel hrt hres hb
    (by rw [hd]; exact ⟨hlive, hobj, Nat.zero_le _, hal blk hb⟩) hi h0
    (by have : (k * (n : Int)) = ((n * k.toNat : Nat) : Int) := by push_cast; rw [Int.toNat_of_nonneg h0, Int.mul_comm]
        rw [this]; omega) hint hacc]
  have e : (k * (n : Int)).toNat = 0 + n * k.toNat := by
    have : (k * (n : Int)) = ((n * k.toNat : Nat) : Int) := by push_cast; rw [Int.toNat_of_nonneg h0, Int.mul_comm]
    rw [this, Int.toNat_natCast]; omega
  rw [e]; exact hc _ hkn

end

end VerifiedCC.Logic.VCG
