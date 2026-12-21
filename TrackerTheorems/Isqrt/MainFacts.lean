/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.MainBody
import TrackerTheorems.Isqrt.IsqrtFacts
import TrackerTheorems.Logic.CallCond

/-!
# Facts of `main`'s body

`main`'s locals `n` and `sum`, both `unsigned long`, their blocks `b`
and `b + 1` in the activation `mA u b`, and the values of `main`'s pure
expressions from their cells (`pv_*`): the reads of the variables, the
loops' tests `n <= 1000000000000UL` and `n < 1000000` and the
separator's test `n == 1000000000000UL` (C17 6.5.8p6, 6.5.9p3), and the
argument of the calls of `isqrt`.
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s locals, in the order of their blocks. -/
def mNames : List String := ["n", "sum"]

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, its locals in the blocks `b` and `b + 1`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) mNames b

/-- Its context. -/
abbrev mX (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, mA u b⟩

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x ∈ mNames) :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x ∈ mNames) :
    (mA u b).localVar x = some (mLV x) := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

theorem mLV_type {x : String} (hx : x ∈ mNames) : (mLV x).type = tULong := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

theorem mLV_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : x ∈ mNames) :
    IntVar L.target (mLV x) 8 false := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [hT]; rcases hx with rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_n (u : Nat) (b : BlockId) : (mA u b).locals "n" = some b :=
  bindFrom_locals (xs := mNames) b 0 (by decide) (by decide)
theorem mA_sum (u : Nat) (b : BlockId) : (mA u b).locals "sum" = some (b + 1) :=
  bindFrom_locals (xs := mNames) b 1 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mX L u b) (.global s none) = some b' := h

/-- The blocks `main`'s variables name: its locals' and the globals'. -/
theorem refBlock_mA {x : VarRef} {b' : BlockId} (h : refBlock (mX L u b) x = some b') :
    b ≤ b' ∧ b' < b + 2 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases hn : y = "n"
    · subst hn; rw [mA_n] at h; cases h; exact .inl (by bomega)
    by_cases hs : y = "sum"
    · subst hs; rw [mA_sum] at h; cases h; exact .inl (by bomega)
    rw [bindFrom_locals_not _ (by simp [mNames, hn, hs])] at h
    simp [Act.start] at h
  | .global s none => exact .inr ⟨s, h⟩
  | .global _ (some _) => simp [refBlock] at h

theorem declVol_mA {x : String} (hx : x ∈ mNames) : declVol (mX L u b) (.local x) = false := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl
end

/-! ### Comparisons

Stated for variables, so that instances at large constants are
applications, with nothing for the kernel to evaluate. -/

theorem cmpNum_le_iff (a c : Int) : cmpNum .le a c = true ↔ a ≤ c := by simp [cmpNum]
theorem cmpNum_lt_iff (a c : Int) : cmpNum .lt a c = true ↔ a < c := by simp [cmpNum]
theorem cmpNum_eq_iff (a c : Int) : cmpNum .eq a c = true ↔ a = c := by simp [cmpNum]

theorem ite_cmp {p : Bool} {q : Prop} [Decidable q] (h : p = true ↔ q) :
    (if p = true then (1 : Int) else 0) = if q then 1 else 0 := by
  by_cases hq : q
  · simp only [h.2 hq, hq, ↓reduceIte]
  · have hp : ¬p = true := fun e => hq (h.1 e)
    simp only [hp, hq, ↓reduceIte, Bool.false_eq_true]

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- The read of a local `x` in the block `c`. -/
theorem pv_rdM {x : String} {c : BlockId} (hx : x ∈ mNames) (hb : (mA u b).locals x = some c) {v : Int}
    (hc : cellVal M c 8 false 8 = some v) (l₁ l₂ : SrcPos) : pureVal (mX L u b) M (rdU x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_mA hx) hb (access_ulong hT), hc]

/-- `n <= 1000000000000UL`, for `n` holding `v`. -/
theorem pv_leTop {v : Nat} (hc : cellVal M b 8 false 8 = some (v : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (leTop l) = some (if v ≤ 1000000000000 then 1 else 0) := by
  have ht : pureVal (mX L u b) M (cTop l[2]!) = some 1000000000000 := rfl
  rw [pureVal, pv_rdM hT (by simp [mNames]) (mA_n u b) hc, ht]
  simp only [cmpIsInt, intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte]
  rw [ite_cmp (cmpNum_le_iff _ _)]
  exact congrArg some
    (ite_congr (propext (show (v : Int) ≤ 1000000000000 ↔ v ≤ 1000000000000 by omega)) (fun _ => rfl) (fun _ => rfl))

/-- `n < 1000000`, for `n` holding `v`. -/
theorem pv_ltM {v : Nat} (hc : cellVal M b 8 false 8 = some (v : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (ltM l) = some (if v < 1000000 then 1 else 0) := by
  rw [pureVal, pv_rdM hT (by simp [mNames]) (mA_n u b) hc, pv_cUA hT (by decide) (by decide)]
  simp only [cmpIsInt, intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte]
  rw [ite_cmp (cmpNum_lt_iff _ _)]
  exact congrArg some
    (ite_congr (propext (show (v : Int) < 1000000 ↔ v < 1000000 by omega)) (fun _ => rfl) (fun _ => rfl))

/-- `n == 1000000000000UL`, for `n` holding `v`. -/
theorem pv_eqTop {v : Nat} (hc : cellVal M b 8 false 8 = some (v : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (.mk (.cmp .eq (.unsigned 64) (rdU "n" l[0]! l[1]!) (cTop l[2]!) false) tInt .rvalue l[3]!) =
      some (if v = 1000000000000 then 1 else 0) := by
  have ht : pureVal (mX L u b) M (cTop l[2]!) = some 1000000000000 := rfl
  rw [pureVal, pv_rdM hT (by simp [mNames]) (mA_n u b) hc, ht]
  simp only [cmpIsInt, intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte]
  rw [ite_cmp (cmpNum_eq_iff _ _)]
  exact congrArg some
    (ite_congr (propext (show (v : Int) = 1000000000000 ↔ v = 1000000000000 by omega)) (fun _ => rfl) (fun _ => rfl))

/-- The argument of `isqrt(n)`. -/
theorem argVals_n {v : Nat} (hc : cellVal M b 8 false 8 = some (v : Int)) (l₁ l₂ : SrcPos) :
    argVals (mX L u b) M (#[rdU "n" l₁ l₂] : Array Expr).toList = some [.int (v : Int)] := by
  simp only [argVals, argVal, pv_rdM hT (by simp [mNames]) (mA_n u b) hc]
end

theorem args_ty (x : String) (l₁ l₂ : SrcPos) :
    (#[rdU x l₁ l₂] : Array Expr).toList.map (·.ty.ty) = [.int .ulong] := rfl

end TrackerTheorems.Isqrt
