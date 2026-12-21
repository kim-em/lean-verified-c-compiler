/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.GcdBody
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.Observed

/-!
# Facts about `gcd`'s and `lcm`'s bodies

The activations of the bodies (`GA`: the parameters `a` and `b` in two
consecutive blocks; a pass of `gcd`'s loop adds `t`), the memory at
their entry for a call with the arguments `x` and `y` (`gEntry`,
`lEntry`: a cell per parameter, `C17 6.9.1p10`), their binding
(`bindParams_g`, `bindParams_l`, and only those), and the values of the
bodies' expressions: the reads of the `unsigned long` variables, `b !=
0` (C17 6.5.9p3), and `a % b` for `b ≠ 0` (6.5.5p5, exact, so no
wrap).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The activations -/

/-- `gcd`'s activation, its parameters `a` and `b` in the blocks `b` and
`b + 1`. -/
abbrev gAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u gDecl gBody) ["a", "b"] b

/-- `lcm`'s activation, its parameters `a` and `b` in the blocks `b` and
`b + 1`. -/
abbrev lAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u lDecl lBody) ["a", "b"] b

/-- `gcd`'s local `x`. -/
def gLV (x : String) : LocalVar := ((Act.start 0 gDecl gBody).localVar x).get!

/-- `lcm`'s local `x`. -/
def lLV (x : String) : LocalVar := ((Act.start 0 lDecl lBody).localVar x).get!

/-- `gcd`'s names. -/
def gNames : List String := ["a", "b", "t"]

/-- **An activation of `gcd`'s body**: of unit `u`, `gcd`'s, `a` and `b`
in the blocks `b` and `b + 1`. -/
structure GA (u : Nat) (b : BlockId) (A : Act) : Prop where
  unit : A.unit = u
  fn : A.fn = gDecl
  body : A.body = gBody
  a : A.locals "a" = some b
  b : A.locals "b" = some (b + 1)

section
variable {L : Linked} {u : Nat} {b c : BlockId} {A : Act}

theorem gA_start : GA u b (gAct u b) where
  unit := rfl
  fn := rfl
  body := rfl
  a := by simp [Act.bind, bindFrom]
  b := by simp [Act.bind, bindFrom]

/-- A pass's block binds `t`. -/
theorem GA.pass (hA : GA u b A) (c : BlockId) : GA u b (bindFrom A ["t"] c) where
  unit := hA.unit
  fn := hA.fn
  body := hA.body
  a := by simp [Act.bind, bindFrom, hA.a]
  b := by simp [Act.bind, bindFrom, hA.b]

theorem pass_t : (bindFrom A ["t"] c).locals "t" = some c := by simp [Act.bind, bindFrom]

theorem GA.lv_eq (hA : GA u b A) {x : String} (hx : x ∈ gNames) : A.localVar x = some (gLV x) := by
  simp only [Act.localVar, hA.body, gLV]
  simp only [gNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

theorem GA.declVol (hA : GA u b A) {x : String} (hx : x ∈ gNames) :
    VerifiedCC.Logic.declVol ⟨L, A⟩ (.local x) = false := by
  simp only [VerifiedCC.Logic.declVol, hA.lv_eq hx]
  simp only [gNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

theorem lAct_localVar {x : String} (hx : x = "a" ∨ x = "b") : (lAct u b).localVar x = some (lLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem lAct_declVol {x : String} (hx : x = "a" ∨ x = "b") :
    VerifiedCC.Logic.declVol ⟨L, lAct u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl <;> rfl

theorem lAct_a : (lAct u b).locals "a" = some b := by simp [Act.bind, bindFrom]
theorem lAct_b : (lAct u b).locals "b" = some (b + 1) := by simp [Act.bind, bindFrom]
end

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem gLV_int {x : String} (hx : x ∈ gNames) : IntVar L.target (gLV x) 8 false := by
  rw [hT]
  simp only [gNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])
end

/-! ### The entries -/

/-- The memory at `gcd`'s entry from the caller's `m`, for the call
`gcd(x, y)`: two cells, at `m.next` and `m.next + 1`. -/
abbrev gEntry (L : Linked) (u : Nat) (m : Mem) (x y : Nat) : Mem :=
  pushArgs (L.declTy u) m gBody.params.toList [.int (x : Int), .int (y : Int)]

/-- The memory at `lcm`'s entry from the caller's `m`, for the call
`lcm(x, y)`. -/
abbrev lEntry (L : Linked) (u : Nat) (m : Mem) (x y : Nat) : Mem :=
  pushArgs (L.declTy u) m lBody.params.toList [.int (x : Int), .int (y : Int)]

section
variable {L : Linked} {u : Nat} {x y : Nat} (hT : L.target = Target.x86_64_linux) (hx : x < 2 ^ 64)
  (hy : y < 2 ^ 64)
include hT hx hy

theorem gArgs_fit : ArgsFit L.target gBody.params.toList [.int (x : Int), .int (y : Int)] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := gBody_params
  rw [he, hT]; exact .int h₁ (fits_unsigned (n := 8) hx) (.int h₂ (fits_unsigned (n := 8) hy) .nil)

theorem lArgs_fit : ArgsFit L.target lBody.params.toList [.int (x : Int), .int (y : Int)] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := lBody_params
  rw [he, hT]; exact .int h₁ (fits_unsigned (n := 8) hx) (.int h₂ (fits_unsigned (n := 8) hy) .nil)

/-- The facts of `gcd`'s entry memory the proof uses. -/
theorem gEntry_facts (m : Mem) :
    Pushed m (gEntry L u m x y) 2 ∧ (gEntry L u m x y).next = m.next + 2 ∧
      cellVal (gEntry L u m x y) m.next 8 false 8 = some (x : Int) ∧
      cellVal (gEntry L u m x y) (m.next + 1) 8 false 8 = some (y : Int) := by
  have hf := gArgs_fit hT hx hy
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_, ?_⟩
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := gBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.int (x : Int), .int (y : Int)] := he ▸ hf
    have h₁' : IntParam L.target p₁ 8 false := hT ▸ h₁
    have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := x) rfl (n := 8) (sg := false) h₁'
    simp only [gEntry, he]
    simpa using this
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := gBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.int (x : Int), .int (y : Int)] := he ▸ hf
    have h₂' : IntParam L.target p₂ 8 false := hT ▸ h₂
    have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := y) rfl (n := 8) (sg := false) h₂'
    simp only [gEntry, he]
    simpa using this

/-- The facts of `lcm`'s entry memory the proof uses. -/
theorem lEntry_facts (m : Mem) :
    Pushed m (lEntry L u m x y) 2 ∧ (lEntry L u m x y).next = m.next + 2 ∧
      cellVal (lEntry L u m x y) m.next 8 false 8 = some (x : Int) ∧
      cellVal (lEntry L u m x y) (m.next + 1) 8 false 8 = some (y : Int) := by
  have hf := lArgs_fit hT hx hy
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_, ?_⟩
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := lBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.int (x : Int), .int (y : Int)] := he ▸ hf
    have h₁' : IntParam L.target p₁ 8 false := hT ▸ h₁
    have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := x) rfl (n := 8) (sg := false) h₁'
    simp only [lEntry, he]
    simpa using this
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := lBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.int (x : Int), .int (y : Int)] := he ▸ hf
    have h₂' : IntParam L.target p₂ 8 false := hT ▸ h₂
    have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := y) rfl (n := 8) (sg := false) h₂'
    simp only [lEntry, he]
    simpa using this

/-- **`gcd`'s parameters bound**: two `unsigned long` cells, at the next
two blocks. -/
theorem bindParams_g {m : Mem} {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u gDecl gBody) m gBody.params.toList [.int (x : Int), .int (y : Int)] (gAct u m.next)
      (gEntry L u m x y) (List.range' m.next 2) := by
  have := bindParams_args (gArgs_fit hT hx hy) (a := Act.start u gDecl gBody) hs
  rwa [gBody_names] at this

/-- The only binding of `gcd`'s parameters to those values is
`bindParams_g`'s. -/
theorem bindParams_g_inv {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L (Act.start u gDecl gBody) m gBody.params.toList [.int (x : Int), .int (y : Int)] a' m' bs) :
    bs = List.range' m.next 2 ∧ a' = gAct u m.next ∧ m' = gEntry L u m x y := by
  have := bindParams_args_inv (gArgs_fit hT hx hy) h
  rwa [gBody_names] at this

/-- **`lcm`'s parameters bound**. -/
theorem bindParams_l {m : Mem} {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u lDecl lBody) m lBody.params.toList [.int (x : Int), .int (y : Int)] (lAct u m.next)
      (lEntry L u m x y) (List.range' m.next 2) := by
  have := bindParams_args (lArgs_fit hT hx hy) (a := Act.start u lDecl lBody) hs
  rwa [lBody_names] at this

/-- The only binding of `lcm`'s parameters is `bindParams_l`'s. -/
theorem bindParams_l_inv {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L (Act.start u lDecl lBody) m lBody.params.toList [.int (x : Int), .int (y : Int)] a' m' bs) :
    bs = List.range' m.next 2 ∧ a' = lAct u m.next ∧ m' = lEntry L u m x y := by
  have := bindParams_args_inv (lArgs_fit hT hx hy) h
  rwa [lBody_names] at this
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
  (hA : GA u b A)
include hT hA

/-- **`b != 0`**, `b` holding `y`: 1 when `y ≠ 0`, 0 when `y = 0`. -/
theorem pv_bNe0 {y : Nat} (hy : cellVal M (b + 1) 8 false 8 = some (y : Int)) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (bNe0 l) = some (if y = 0 then 0 else 1) := by
  rw [pureVal, pv_rdU hT hA.b (hA.declVol (by simp [gNames])) hy, pv_cUA hT (by decide) (by decide)]
  simp [cmpNum, cmpIsInt, intTy_tULong, Ast.Expr.ty]

/-- **`a % b`**, `a` holding `x` and `b` holding `y ≠ 0`: `x % y`. -/
theorem pv_aRemB {x y : Nat} (hx : cellVal M b 8 false 8 = some (x : Int))
    (hy : cellVal M (b + 1) 8 false 8 = some (y : Int)) (hy0 : y ≠ 0) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (aRemB l) = some ((x % y : Nat) : Int) := by
  rw [pureVal, pv_rdU hT hA.a (hA.declVol (by simp [gNames])) hx, pv_rdU hT hA.b (hA.declVol (by simp [gNames])) hy]
  have hy' : (y : Int) ≠ 0 := by omega
  simp [intTy_tULong, arithIntOf, Ast.Expr.ty, intArith_rem_unsigned hy']
end

end TrackerTheorems.Gcdkr
