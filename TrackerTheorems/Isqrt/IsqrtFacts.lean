/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.IsqrtBody
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.Observed

/-!
# Facts about `isqrt`'s body

The activations of the body (`IA`: the parameter `n`, then `x` and `y`,
in three consecutive blocks), the memory at its entry for a call with
the argument `n` (`iEntry`: a cell for the parameter, C17 6.9.1p10), its
binding (`bindParams_i`, and only that), and the values of the body's
expressions: the reads of the `unsigned long` variables, the tests
`n < 2` and `y < x` (C17 6.5.8p6), and the estimates `(n + 1) / 2` and
`(x + n / x) / 2` where they do not wrap (6.2.5p9) and `x ≠ 0` (6.5.5p5).
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The activations -/

/-- `isqrt`'s activation at its entry, its parameter `n` in the block
`b`. -/
abbrev iAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u iDecl iBody) ["n"] b

/-- `isqrt`'s activation in its body's block, `n` in the block `b` and
`x` and `y` in the next two. -/
abbrev iBAct (u : Nat) (b : BlockId) : Act := bindFrom (iAct u b) ["x", "y"] (b + 1)

/-- `isqrt`'s local `x`. -/
def iLV (x : String) : LocalVar := ((Act.start 0 iDecl iBody).localVar x).get!

/-- `isqrt`'s names. -/
def iNames : List String := ["n", "x", "y"]

/-- **An activation of `isqrt`'s body**: of unit `u`, `isqrt`'s, `n`,
`x` and `y` in the blocks `b` to `b + 2`. -/
structure IA (u : Nat) (b : BlockId) (A : Act) : Prop where
  unit : A.unit = u
  fn : A.fn = iDecl
  body : A.body = iBody
  n : A.locals "n" = some b
  x : A.locals "x" = some (b + 1)
  y : A.locals "y" = some (b + 2)

section
variable {L : Linked} {u : Nat} {b : BlockId} {A : Act}

theorem iA_start : IA u b (iBAct u b) where
  unit := rfl
  fn := rfl
  body := rfl
  n := by simp [Act.bind, bindFrom]
  x := by simp [Act.bind, bindFrom]
  y := by simp [Act.bind, bindFrom, Nat.add_assoc]

theorem IA.lv_eq (hA : IA u b A) {x : String} (hx : x ∈ iNames) : A.localVar x = some (iLV x) := by
  simp only [Act.localVar, hA.body, iLV]
  simp only [iNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

theorem IA.declVol (hA : IA u b A) {x : String} (hx : x ∈ iNames) :
    VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false := by
  simp only [VerifiedCC.Logic.declVol, hA.lv_eq hx]
  simp only [iNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

theorem iAct_localVar {x : String} (hx : x ∈ iNames) : (iAct u b).localVar x = some (iLV x) := by
  simp only [iNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl
end

theorem iLV_int {L : Linked} (hT : L.target = Target.x86_64_linux) {x : String} (hx : x ∈ iNames) :
    IntVar L.target (iLV x) 8 false := by
  rw [hT]
  simp only [iNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

/-! ### The entry -/

/-- The memory at `isqrt`'s entry from the caller's `m`, for the call
`isqrt(n)`: a cell at `m.next`. -/
abbrev iEntry (L : Linked) (u : Nat) (m : Mem) (n : Nat) : Mem :=
  pushArgs (L.declTy u) m iBody.params.toList [.int (n : Int)]

section
variable {L : Linked} {u : Nat} {n : Nat} (hT : L.target = Target.x86_64_linux) (hn : n < 2 ^ 64)
include hT hn

theorem iArgs_fit : ArgsFit L.target iBody.params.toList [.int (n : Int)] := by
  obtain ⟨p, he, h⟩ := iBody_params
  rw [he, hT]; exact .int h (fits_unsigned (n := 8) hn) .nil

/-- The facts of `isqrt`'s entry memory the proof uses. -/
theorem iEntry_facts (m : Mem) :
    Pushed m (iEntry L u m n) 1 ∧ (iEntry L u m n).next = m.next + 1 ∧
      cellVal (iEntry L u m n) m.next 8 false 8 = some (n : Int) := by
  have hf := iArgs_fit hT hn
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_⟩
  obtain ⟨p, he, h⟩ := iBody_params
  have hf' : ArgsFit L.target [p] [.int (n : Int)] := he ▸ hf
  have h' : IntParam L.target p 8 false := hT ▸ h
  have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := n) rfl (n := 8) (sg := false) h'
  simp only [iEntry, he]
  simpa using this

/-- **`isqrt`'s parameter bound**: an `unsigned long` cell, at the next
block. -/
theorem bindParams_i {m : Mem} {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u iDecl iBody) m iBody.params.toList [.int (n : Int)] (iAct u m.next)
      (iEntry L u m n) (List.range' m.next 1) := by
  have := bindParams_args (iArgs_fit hT hn) (a := Act.start u iDecl iBody) hs
  rwa [iBody_names] at this

/-- The only binding of `isqrt`'s parameter to that value is
`bindParams_i`'s. -/
theorem bindParams_i_inv {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L (Act.start u iDecl iBody) m iBody.params.toList [.int (n : Int)] a' m' bs) :
    bs = List.range' m.next 1 ∧ a' = iAct u m.next ∧ m' = iEntry L u m n := by
  have := bindParams_args_inv (iArgs_fit hT hn) h
  rwa [iBody_names] at this
end

/-! ### Values -/

section
variable {L : Linked} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- The read of an `unsigned long` variable whose cell `c` holds `v`. -/
theorem pv_rdU {x : String} {c : BlockId} (hc : A.locals x = some c)
    (hd : VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false) {v : Int} (hv : cellVal M c 8 false 8 = some v)
    (l₁ l₂ : SrcPos) : pureVal ⟨L, A⟩ M (rdU x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl hd (by simpa [refBlock] using hc) (access_ulong hT), hv]

/-- An `int` constant `k`, in range, converted to `unsigned long`. -/
theorem pv_cUA {k : Int} (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (cUA k l₁ l₂) = some k := by
  simp only [pureVal, intConvKind, intTy_tInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
  show some (convInt L.target .ulong k) = _
  rw [convInt_ulong hT h0 (by omega)]
end

section
variable {L : Linked} {u : Nat} {b : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hA : IA u b A)
include hT hA

theorem pv_n {n : Nat} (hn : cellVal M b 8 false 8 = some (n : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (rdU "n" l₁ l₂) = some (n : Int) :=
  pv_rdU hT hA.n (hA.declVol (by simp [iNames])) hn l₁ l₂

theorem pv_x {x : Nat} (hx : cellVal M (b + 1) 8 false 8 = some (x : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (rdU "x" l₁ l₂) = some (x : Int) :=
  pv_rdU hT hA.x (hA.declVol (by simp [iNames])) hx l₁ l₂

theorem pv_y {y : Nat} (hy : cellVal M (b + 2) 8 false 8 = some (y : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (rdU "y" l₁ l₂) = some (y : Int) :=
  pv_rdU hT hA.y (hA.declVol (by simp [iNames])) hy l₁ l₂

/-- **`n < 2`**, `n` holding `n`: 1 when `n < 2`, 0 otherwise. -/
theorem pv_nLt2 {n : Nat} (hn : cellVal M b 8 false 8 = some (n : Int)) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (nLt2 l) = some (if n < 2 then 1 else 0) := by
  rw [pureVal, pv_n hT hA hn, pv_cUA hT (by decide) (by decide)]
  simp [cmpNum, cmpIsInt, intTy_tULong, Ast.Expr.ty]
  by_cases h : n < 2 <;> simp [h] <;> omega

/-- **`y < x`**: 1 when `y < x`, 0 otherwise. -/
theorem pv_yLtX {x y : Nat} (hx : cellVal M (b + 1) 8 false 8 = some (x : Int))
    (hy : cellVal M (b + 2) 8 false 8 = some (y : Int)) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (yLtX l) = some (if y < x then 1 else 0) := by
  rw [pureVal, pv_y hT hA hy, pv_x hT hA hx]
  simp [cmpNum, cmpIsInt, intTy_tULong, Ast.Expr.ty]

/-- **`(n + 1) / 2`**, for `n + 1 < 2 ^ 64`: no wrap. -/
theorem pv_y0 {n : Nat} (hn : cellVal M b 8 false 8 = some (n : Int)) (h64 : n + 1 < 2 ^ 64) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (y0E l) = some (((n + 1) / 2 : Nat) : Int) := by
  have hadd : pureVal ⟨L, A⟩ M (.mk (.arith .add (.unsigned 64) (rdU "n" l[0]! l[1]!) (cUA 1 l[2]! l[3]!) false)
      tULong .rvalue l[4]!) = some ((n + 1 : Nat) : Int) := by
    rw [pureVal, pv_n hT hA hn, pv_cUA hT (by decide) (by decide)]
    simp only [intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, arithIntOf, intArith_add_unsigned]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl
  rw [pureVal, hadd, pv_cUA hT (by decide) (by decide)]
  simp only [intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, arithIntOf,
    intArith_div_unsigned (show (2 : Int) ≠ 0 by decide)]
  push_cast; try rfl

/-- **`(x + n / x) / 2`**, for `x ≠ 0` and `x + n / x < 2 ^ 64`: no wrap,
and no division by zero. -/
theorem pv_next {n x : Nat} (hn : cellVal M b 8 false 8 = some (n : Int))
    (hx : cellVal M (b + 1) 8 false 8 = some (x : Int)) (hx0 : x ≠ 0) (h64 : x + n / x < 2 ^ 64) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (nextE l) = some (((x + n / x) / 2 : Nat) : Int) := by
  have hx0' : (x : Int) ≠ 0 := by omega
  have hdiv : pureVal ⟨L, A⟩ M (.mk (.arith .div (.unsigned 64) (rdU "n" l[2]! l[3]!) (rdU "x" l[4]! l[5]!) false)
      tULong .rvalue l[6]!) = some ((n / x : Nat) : Int) := by
    rw [pureVal, pv_n hT hA hn, pv_x hT hA hx]
    simp only [intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, arithIntOf, intArith_div_unsigned hx0']
    push_cast; rfl
  have hadd : pureVal ⟨L, A⟩ M (.mk (.arith .add (.unsigned 64) (rdU "x" l[0]! l[1]!)
      (.mk (.arith .div (.unsigned 64) (rdU "n" l[2]! l[3]!) (rdU "x" l[4]! l[5]!) false) tULong .rvalue l[6]!) false)
      tULong .rvalue l[7]!) = some ((x + n / x : Nat) : Int) := by
    rw [pureVal, pv_x hT hA hx, hdiv]
    simp only [intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, arithIntOf, intArith_add_unsigned]
    rw [← Int.natCast_add, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h64)]
  rw [pureVal, hadd, pv_cUA hT (by decide) (by decide)]
  simp only [intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, arithIntOf,
    intArith_div_unsigned (show (2 : Int) ≠ 0 by decide)]
  push_cast; try rfl
end

end TrackerTheorems.Isqrt
