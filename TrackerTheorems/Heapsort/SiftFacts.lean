/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftSpec
import TrackerTheorems.Heapsort.HeapRead
import TrackerTheorems.Logic.Bits
import VerifiedCCLogic.Cond
import VerifiedCCLogic.IncDec

/-!
# Facts about `sift`'s body

The activations of `sift`'s body (`SA`: its parameters `i` and `n` in
the blocks `b` and `b + 1`) and of its loop's body (`siftIAct`: `c` and
`t` in two more blocks; between passes the activation still maps them
to the previous pass's blocks, then dead, and re-entering the body
rebinds them, `Act.bind` replacing the entries, C17 6.2.4p6); the
locals' types (`int`, and `struct rec`, 8 bytes aligned to 4); and the
values the loop body computes, from the cells of `i`, `n` and `c` and
the heap's records (`HeapRead`):

* `pureVal_initC`: `2 * i + 1` (C17 6.5.5p4, 6.5.6p5, no overflow for
  `i < 5000`);
* `pureVal_geCN`, `pureVal_geKeys`: `c >= n` and `heap[i].key >=
  heap[c].key` (6.5.8p6);
* `condVal_rightE`: `c + 1 < n && heap[c + 1].key > heap[c].key`,
  whose right operand is evaluated only when the left one is not 0
  (6.5.13p4): at `c + 1 = n` the element `heap[c + 1]` may be one past
  the heap's 5000 records, and is not read.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The activations -/

/-- The activation of the loop's body from the loop's `A`: `c` and `t`
in `c₀` and `c₀ + 1`. -/
abbrev siftIAct (A : Act) (c₀ : BlockId) : Act := bindFrom A ["c", "t"] c₀

/-- `sift`'s local `x`. -/
def sLV (x : String) : LocalVar := ((Act.start 0 siftDecl siftBody).localVar x).get!

/-- **An activation of `sift`'s body**: of unit `u`, `sift`'s, its
parameters `i` and `n` in the blocks `b` and `b + 1`. -/
structure SA (u : Nat) (b : BlockId) (A : Act) : Prop where
  unit : A.unit = u
  fn : A.fn = siftDecl
  body : A.body = siftBody
  i : A.locals "i" = some b
  n : A.locals "n" = some (b + 1)

section
variable {u : Nat} {b c₀ : BlockId} {A : Act}

theorem sa_start : SA u b (siftAct u b) where
  unit := rfl
  fn := rfl
  body := rfl
  i := by simp [Act.bind, bindFrom]
  n := by simp [Act.bind, bindFrom]

theorem SA.inner (hA : SA u b A) (c₀ : BlockId) : SA u b (siftIAct A c₀) where
  unit := hA.unit
  fn := hA.fn
  body := hA.body
  i := by simp [Act.bind, bindFrom, hA.i]
  n := by simp [Act.bind, bindFrom, hA.n]

theorem siftIAct_c : (siftIAct A c₀).locals "c" = some c₀ := by simp [Act.bind, bindFrom]
theorem siftIAct_t : (siftIAct A c₀).locals "t" = some (c₀ + 1) := by simp [Act.bind, bindFrom]

theorem SA.lv_eq (hA : SA u b A) {x : String} (hx : x = "i" ∨ x = "n" ∨ x = "c" ∨ x = "t") :
    A.localVar x = some (sLV x) := by
  simp only [Act.localVar, hA.body, sLV]
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem SA.declVol {L : Linked} (hA : SA u b A) {x : String} (hx : x = "i" ∨ x = "n" ∨ x = "c" ∨ x = "t") :
    VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false := by
  simp only [VerifiedCC.Logic.declVol, hA.lv_eq hx]
  rcases hx with rfl | rfl | rfl | rfl <;> rfl
end

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem sLV_int {x : String} (hx : x = "i" ∨ x = "n" ∨ x = "c") : IntVar L.target (sLV x) 4 true := by
  rw [hT]
  rcases hx with rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem sLV_t_obj {u : Nat} (hC : L.comps u = program.composites) : LocalObj L.target (L.comps u) (sLV "t") 8 4 := by
  rw [hT, hC]; exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, .inl (by decide), by decide⟩

theorem access_tInt : accessOf L.target tInt = some (.int 4 true, 4) := by rw [hT]; rfl
theorem access_tUInt : accessOf L.target tUInt = some (.int 4 false, 4) := by rw [hT]; rfl

theorem convInt_int' {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)
end

/-- **The heap's context in an activation of `sift`'s body.** -/
theorem SA.heapCtx {L : Linked} {u bs bh : Nat} {b : BlockId} {A : Act} (hL : SiftLink L u bs bh) (hA : SA u b A) :
    HeapCtx ⟨L, A⟩ bh where
  target := hL.target
  unit := by rw [hA.unit]; exact hL.unit
  comps := by rw [hA.unit]; exact hL.comps
  resolve := by rw [hA.unit]; exact hL.resolveHeap

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hA : SA u b A)
include hT hA

/-- The value of `x` (`i`, `n` or `c`), read from its cell. -/
theorem pureVal_rdI {x : String} {bx : BlockId} (hx : x = "i" ∨ x = "n" ∨ x = "c") (hb : A.locals x = some bx)
    {v : Int} (hc : cellVal M bx 4 true 4 = some v) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (rdI x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (hA.declVol (by rcases hx with rfl | rfl | rfl <;> simp)) (show refBlock ⟨L, A⟩ (.local x) = some bx from hb)
    (access_tInt hT), hc]

/-- `x + 1`, `int`, for `x` (`i`, `n` or `c`) holding `0 ≤ v < 2 ^ 31 - 1`. -/
theorem pureVal_plus1 {x : String} {bx : BlockId} (hx : x = "i" ∨ x = "n" ∨ x = "c") (hb : A.locals x = some bx)
    {v : Int} (hc : cellVal M bx 4 true 4 = some v) (h0 : 0 ≤ v) (h1 : v < 2 ^ 31 - 1) (l₀ l₀' l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (plus1 (rdI x l₀ l₀') l₁ l₂) = some (v + 1) := by
  rw [pureVal, pureVal_rdI hT hA hx hb hc]
  simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
    QualType.quals, ↓reduceIte, Option.bind_some]
  exact intArith_add_signed (w := 32) ⟨by omega, by omega⟩

/-- `2 * i + 1`, for `0 ≤ i < 5000`. -/
theorem pureVal_initCE {i : Nat} (hi : cellVal M b 4 true 4 = some (i : Int)) (h5 : i < 5000) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (.mk (.arith .add (.signed 32)
      (.mk (.arith .mul (.signed 32) (cI 2 l[0]!) (rdI "i" l[1]! l[2]!) false) tInt .rvalue l[3]!) (cI 1 l[4]!) false)
      tInt .rvalue l[5]!) = some ((2 * i + 1 : Nat) : Int) := by
  have hr := pureVal_rdI hT hA (.inl rfl) hA.i hi l[1]! l[2]!
  have hm : pureVal ⟨L, A⟩ M (.mk (.arith .mul (.signed 32) (cI 2 l[0]!) (rdI "i" l[1]! l[2]!) false) tInt .rvalue l[3]!) =
      some (2 * (i : Int)) := by
    rw [pureVal, hr]
    simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
      QualType.quals, ↓reduceIte, Option.bind_some]
    exact intArith_mul_signed (w := 32) ⟨by omega, by omega⟩
  rw [pureVal, hm]
  simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
    QualType.quals, ↓reduceIte, Option.bind_some]
  rw [intArith_add_signed (w := 32) ⟨by omega, by omega⟩]; push_cast; rfl

/-- `c >= n`. -/
theorem pureVal_geCN {bc : BlockId} (hbc : A.locals "c" = some bc) {c n : Int} (hc : cellVal M bc 4 true 4 = some c)
    (hn : cellVal M (b + 1) 4 true 4 = some n) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (geCN l) = some (if c ≥ n then 1 else 0) := by
  rw [pureVal, pureVal_rdI hT hA (.inr (.inr rfl)) hbc hc, pureVal_rdI hT hA (.inr (.inl rfl)) hA.n hn]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
end

section
variable {L : Linked} {u bs bh : Nat} {b : BlockId} {A : Act} {M : Mem} {a : Arr} (hL : SiftLink L u bs bh)
  (hA : SA u b A) (hH : HeapHolds bh M a) (hF : Fits a)
include hL hA hH hF

/-- `heap[i].key >= heap[c].key`, for `i, c < 5000`. -/
theorem pureVal_geKeys {bc : BlockId} (hbc : A.locals "c" = some bc) {i c : Nat}
    (hi : cellVal M b 4 true 4 = some (i : Int)) (hc : cellVal M bc 4 true 4 = some (c : Int)) (hi5 : i < 5000)
    (hc5 : c < 5000) (li lc l : List SrcPos) :
    pureVal ⟨L, A⟩ M (geKeys li lc l) = some (if (a c).1 ≤ (a i).1 then 1 else 0) := by
  have hX := hA.heapCtx hL
  rw [pureVal, pureVal_keyE hX hH (pureVal_rdI hL.target hA (.inl rfl) hA.i hi _ _) hi5 (hF i hi5).1,
    pureVal_keyE hX hH (pureVal_rdI hL.target hA (.inr (.inr rfl)) hbc hc _ _) hc5 (hF c hc5).1]
  simp (config := { decide := true }) only [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
    Option.bind_some, ↓reduceIte]
  by_cases h : (a c).1 ≤ (a i).1 <;> simp [h] <;> omega

/-- **`c + 1 < n && heap[c + 1].key > heap[c].key`**, for `c < n ≤
5000`: whether `c + 1` is the larger child, the right operand not read
when `c + 1 = n`. -/
theorem condVal_rightE {bc : BlockId} (hbc : A.locals "c" = some bc) {c n : Nat}
    (hc : cellVal M bc 4 true 4 = some (c : Int)) (hn : cellVal M (b + 1) 4 true 4 = some (n : Int)) (hcn : c < n)
    (hn5 : n ≤ 5000) (l lr lc : List SrcPos) :
    condVal ⟨L, A⟩ M (rightE l lr lc) = some (if c + 1 < n ∧ (a c).1 < (a (c + 1)).1 then 1 else 0) := by
  have hT := hL.target
  have hX := hA.heapCtx hL
  have hrc : ∀ l₁ l₂, pureVal ⟨L, A⟩ M (rdI "c" l₁ l₂) = some (c : Int) := fun l₁ l₂ =>
    pureVal_rdI hT hA (.inr (.inr rfl)) hbc hc l₁ l₂
  have hp1 : ∀ l₁ l₂ l₃ l₄, pureVal ⟨L, A⟩ M (plus1 (rdI "c" l₁ l₂) l₃ l₄) = some ((c + 1 : Nat) : Int) :=
    fun l₁ l₂ l₃ l₄ => by
      rw [pureVal_plus1 hT hA (.inr (.inr rfl)) hbc hc (by omega) (by omega)]; push_cast; rfl
  have hlt : pureVal ⟨L, A⟩ M (.mk (.cmp .lt (.signed 32) (plus1 (rdI "c" l[0]! l[1]!) l[2]! l[3]!)
      (rdI "n" l[4]! l[5]!) false) tInt .rvalue l[6]!) = some (if c + 1 < n then 1 else 0) := by
    rw [pureVal, hp1, pureVal_rdI hT hA (.inr (.inl rfl)) hA.n hn]
    simp (config := { decide := true }) only [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
      Option.bind_some, ↓reduceIte]
    by_cases h : c + 1 < n <;> simp [h] <;> omega
  simp only [rightE, condVal]
  rw [hlt]
  by_cases h : c + 1 < n
  · simp only [h, ↓reduceIte, true_and]
    have hgt : pureVal ⟨L, A⟩ M (.mk (.cmp .gt (.unsigned 32) (keyE (plus1 (rdI "c" l[7]! l[8]!) l[9]! l[10]!) lr)
        (keyE (rdI "c" l[11]! l[12]!) lc) false) tInt .rvalue l[13]!) =
        some (if (a c).1 < (a (c + 1)).1 then 1 else 0) := by
      rw [pureVal, pureVal_keyE hX hH (hp1 _ _ _ _) (by omega) (hF (c + 1) (by omega)).1,
        pureVal_keyE hX hH (hrc _ _) (by omega) (hF c (by omega)).1]
      simp (config := { decide := true }) only [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
        Option.bind_some, ↓reduceIte]
      by_cases h' : (a c).1 < (a (c + 1)).1 <;> simp [h'] <;> omega
    rw [hgt]
    by_cases h' : (a c).1 < (a (c + 1)).1 <;> simp [h']
  · simp [h]
end

end TrackerTheorems.Heapsort
