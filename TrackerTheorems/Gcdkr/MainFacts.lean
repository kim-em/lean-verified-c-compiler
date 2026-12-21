/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.MainBody
import TrackerTheorems.Gcdkr.GcdFacts
import TrackerTheorems.Logic.CallCond

/-!
# Facts of `main`'s body

`main`'s locals `i`, `j`, `l` and `sum`, all `unsigned long`, their
blocks `b` to `b + 3` in the activation `mA u b`, and the values of
`main`'s pure expressions from their cells (`pv_*`): the reads of the
variables, the loops' tests `x <= n` and the separator's test `j == 12`
(C17 6.5.8p6, 6.5.9p3), and the arguments of the calls of `gcd` and
`lcm`.
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s locals, in the order of their blocks. -/
def mNames : List String := ["i", "j", "l", "sum"]

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, its locals in the blocks `b` to `b + 3`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) mNames b

/-- Its context. -/
abbrev mX (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, mA u b⟩

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x ∈ mNames) :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x ∈ mNames) :
    (mA u b).localVar x = some (mLV x) := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem mLV_type {x : String} (hx : x ∈ mNames) : (mLV x).type = tULong := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem mLV_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : x ∈ mNames) :
    IntVar L.target (mLV x) 8 false := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [hT]; rcases hx with rfl | rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some b :=
  bindFrom_locals (xs := mNames) b 0 (by decide) (by decide)
theorem mA_j (u : Nat) (b : BlockId) : (mA u b).locals "j" = some (b + 1) :=
  bindFrom_locals (xs := mNames) b 1 (by decide) (by decide)
theorem mA_l (u : Nat) (b : BlockId) : (mA u b).locals "l" = some (b + 2) :=
  bindFrom_locals (xs := mNames) b 2 (by decide) (by decide)
theorem mA_sum (u : Nat) (b : BlockId) : (mA u b).locals "sum" = some (b + 3) :=
  bindFrom_locals (xs := mNames) b 3 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mX L u b) (.global s none) = some b' := h

/-- The blocks `main`'s variables name: its locals' and the globals'. -/
theorem refBlock_mA {x : VarRef} {b' : BlockId} (h : refBlock (mX L u b) x = some b') :
    b ≤ b' ∧ b' < b + 4 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases hi : y = "i"
    · subst hi; rw [mA_i] at h; cases h; exact .inl (by bomega)
    by_cases hj : y = "j"
    · subst hj; rw [mA_j] at h; cases h; exact .inl (by bomega)
    by_cases hl : y = "l"
    · subst hl; rw [mA_l] at h; cases h; exact .inl (by bomega)
    by_cases hs : y = "sum"
    · subst hs; rw [mA_sum] at h; cases h; exact .inl (by bomega)
    rw [bindFrom_locals_not _ (by simp [mNames, hi, hj, hl, hs])] at h
    simp [Act.start] at h
  | .global s none => exact .inr ⟨s, h⟩
  | .global _ (some _) => simp [refBlock] at h

theorem declVol_mA {x : String} (hx : x ∈ mNames) : declVol (mX L u b) (.local x) = false := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- The read of a local `x` in the block `c`. -/
theorem pv_rdM {x : String} {c : BlockId} (hx : x ∈ mNames) (hb : (mA u b).locals x = some c) {v : Int}
    (hc : cellVal M c 8 false 8 = some v) (l₁ l₂ : SrcPos) : pureVal (mX L u b) M (rdU x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_mA hx) hb (access_ulong hT), hc]

/-- `x <= n`, for `x` holding `v`. -/
theorem pv_leS {x : String} {c : BlockId} (hx : x ∈ mNames) (hb : (mA u b).locals x = some c) {v : Nat}
    (hc : cellVal M c 8 false 8 = some (v : Int)) {n : Int} (h0 : 0 ≤ n) (h1 : n < 2 ^ 31) (l : List SrcPos) :
    pureVal (mX L u b) M (leS x n l) = some (if (v : Int) ≤ n then 1 else 0) := by
  rw [pureVal, pv_rdM hT hx hb hc, pv_cUA hT h0 h1]
  simp [cmpNum, cmpIsInt, intTy_tULong, Ast.Expr.ty]

/-- `j == 12`, for `j` holding `v`. -/
theorem pv_eq12 {v : Nat} (hc : cellVal M (b + 1) 8 false 8 = some (v : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (.mk (.cmp .eq (.unsigned 64) (rdU "j" l[0]! l[1]!) (cUA 12 l[2]! l[3]!) false) tInt .rvalue
      l[4]!) = some (if v = 12 then 1 else 0) := by
  rw [pureVal, pv_rdM hT (by simp [mNames]) (mA_j u b) hc, pv_cUA hT (by decide) (by decide)]
  simp [cmpNum, cmpIsInt, intTy_tULong, Ast.Expr.ty]
  by_cases h : v = 12 <;> simp [h] <;> omega

/-- The arguments of `gcd(i, j)`. -/
theorem argVals_ij {i j : Nat} (hi : cellVal M b 8 false 8 = some (i : Int))
    (hj : cellVal M (b + 1) 8 false 8 = some (j : Int)) (l : List SrcPos) :
    argVals (mX L u b) M (#[rdU "i" l[2]! l[3]!, rdU "j" l[4]! l[5]!] : Array Expr).toList =
      some [.int (i : Int), .int (j : Int)] := by
  simp only [argVals, argVal, pv_rdM hT (by simp [mNames]) (mA_i u b) hi,
    pv_rdM hT (by simp [mNames]) (mA_j u b) hj]

/-- The arguments of `lcm(l, i)`. -/
theorem argVals_li {x i : Nat} (hl : cellVal M (b + 2) 8 false 8 = some (x : Int))
    (hi : cellVal M b 8 false 8 = some (i : Int)) (l : List SrcPos) :
    argVals (mX L u b) M (#[rdU "l" l[2]! l[3]!, rdU "i" l[4]! l[5]!] : Array Expr).toList =
      some [.int (x : Int), .int (i : Int)] := by
  simp only [argVals, argVal, pv_rdM hT (by simp [mNames]) (mA_l u b) hl,
    pv_rdM hT (by simp [mNames]) (mA_i u b) hi]
end

theorem args_ty (x y : String) (l₁ l₂ l₃ l₄ : SrcPos) :
    (#[rdU x l₁ l₂, rdU y l₃ l₄] : Array Expr).toList.map (·.ty.ty) = [.int .ulong, .int .ulong] := rfl

end TrackerTheorems.Gcdkr
