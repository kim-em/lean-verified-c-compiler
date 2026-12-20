/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.MainBody
import TrackerTheorems.Ptrdiff.PrintFacts

/-!
# Facts of `main`'s body

`main`'s locals `end` (an `int *`), `v` (an `int`) and `at` (a `long`,
the loop body's): `end` and `v` in the blocks `b` and `b + 1` of the
activation `mA u b`, and `at` in the block `c` of the loop body's
`mAt u b c`. The values of `main`'s pure integer expressions from the
cells of `v` and `at` (`pv_*`): the loop's condition `v < 10`, the digit
`'0' + v`, and the parts of `at == 12 ? -1 : at`.
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `end` in the block `b`, `v` in `b + 1`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["end", "v"] b

/-- The loop body's activation, `at` in the block `c`. -/
abbrev mAt (u : Nat) (b c : BlockId) : Act := (mA u b).bind "at" c

/-- Its context. -/
abbrev mX (L : Linked) (a : Act) : Ctx := ⟨L, a⟩

section
variable {L : Linked} {u : Nat} {b c : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x = "end" ∨ x = "v" ∨ x = "at") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x = "end" ∨ x = "v" ∨ x = "at") :
    (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mAt_localVar (u : Nat) (b c : BlockId) {x : String} (hx : x = "end" ∨ x = "v" ∨ x = "at") :
    (mAt u b c).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mLV_end : (mLV "end").type = tP := by rfl
theorem mLV_v : (mLV "v").type = tI := by rfl
theorem mLV_at : (mLV "at").type = tL := by rfl
theorem mLV_end_align : (mLV "end").align = 8 := by rfl

theorem mLV_v_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "v") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_at_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "at") 8 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_end (u : Nat) (b : BlockId) : (mA u b).locals "end" = some b :=
  bindFrom_locals (xs := ["end", "v"]) b 0 (by decide) (by decide)

theorem mA_v (u : Nat) (b : BlockId) : (mA u b).locals "v" = some (b + 1) :=
  bindFrom_locals (xs := ["end", "v"]) b 1 (by decide) (by decide)

theorem mAt_at (u : Nat) (b c : BlockId) : (mAt u b c).locals "at" = some c := by
  simp [Act.bind]

theorem mAt_end (u : Nat) (b c : BlockId) : (mAt u b c).locals "end" = some b := by
  simp only [Act.bind]; simp only [show ("end" = "at") = False by decide, ↓reduceIte]; exact mA_end u b

theorem mAt_v (u : Nat) (b c : BlockId) : (mAt u b c).locals "v" = some (b + 1) := by
  simp only [Act.bind]; simp only [show ("v" = "at") = False by decide, ↓reduceIte]; exact mA_v u b

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl
theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl
theorem mAt_unit (u : Nat) (b c : BlockId) : (mAt u b c).unit = u := rfl
theorem mAt_fn (u : Nat) (b c : BlockId) : (mAt u b c).fn = mainDecl := rfl

/-- The blocks `main`'s variables name in `mA`: its locals' and the
globals'. -/
theorem refBlock_mA {x : VarRef} {b' : BlockId} (h : refBlock (mX L (mA u b)) x = some b') :
    b' = b ∨ b' = b + 1 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases he : y = "end"
    · subst he; rw [mA_end] at h; cases h; exact .inl rfl
    by_cases hv : y = "v"
    · subst hv; rw [mA_v] at h; cases h; exact .inr (.inl rfl)
    rw [bindFrom_locals_not _ (by simp [he, hv])] at h
    simp [Act.start] at h
  | .global s none => exact .inr (.inr ⟨s, h⟩)
  | .global _ (some _) => simp [refBlock] at h

/-- The blocks `main`'s variables name in `mAt`: its locals' and the
globals'. -/
theorem refBlock_mAt {x : VarRef} {b' : BlockId} (h : refBlock (mX L (mAt u b c)) x = some b') :
    b' = c ∨ b' = b ∨ b' = b + 1 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock, Act.bind] at h
    by_cases ha : y = "at"
    · subst ha; simp at h; exact .inl h.symm
    simp only [ha, ↓reduceIte] at h
    exact .inr (refBlock_mA (x := .local y) h)
  | .global s none => exact .inr (.inr (.inr ⟨s, h⟩))
  | .global _ (some _) => simp [refBlock] at h

theorem declVol_mA {x : String} (hx : x = "end" ∨ x = "v" ∨ x = "at") : declVol (mX L (mA u b)) (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem declVol_mAt {x : String} (hx : x = "end" ∨ x = "v" ∨ x = "at") :
    declVol (mX L (mAt u b c)) (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem refBlock_global {a : Act} {s : String} {b' : BlockId} (h : L.resolve a.unit s = some b') :
    refBlock (mX L a) (.global s none) = some b' := h
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b c : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_tI : accessOf L.target tI = some (.int 4 true, 4) := by rw [hT]; rfl

/-- The value of `v`, from its cell, in `mA` or `mAt` (`ha`). -/
theorem pv_rdV {a : Act} (ha : a.locals "v" = some (b + 1)) (hd : declVol (mX L a) (.local "v") = false) {x : Int}
    (hc : cellVal M (b + 1) 4 true 4 = some x) (l₁ l₂ : SrcPos) : pureVal (mX L a) M (rdV l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl hd (show refBlock (mX L a) (.local "v") = some (b + 1) from ha) (access_tI hT), hc]

/-- The value of `at`, from its cell `c`, in `mAt`. -/
theorem pv_rdAt {x : Int} (hc : cellVal M c 8 true 8 = some x) (l₁ l₂ : SrcPos) :
    pureVal (mX L (mAt u b c)) M (rdAt l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_mAt (.inr (.inr rfl)))
    (show refBlock (mX L (mAt u b c)) (.local "at") = some c from mAt_at u b c) (access_tL hT), hc]

variable {x : Int} (hc : cellVal M (b + 1) 4 true 4 = some x)
include hc

/-- `v < 10`, in `mA`. -/
theorem pv_condM (l : List SrcPos) :
    pureVal (mX L (mA u b)) M (condM l) = some (if x < 10 then 1 else 0) := by
  rw [pureVal, pv_rdV hT (mA_v u b) (declVol_mA (.inr (.inl rfl))) hc]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, pureVal]

/-- `'0' + v`, in `mAt`, for `0 ≤ v < 10`. -/
theorem pv_digitV (h0 : 0 ≤ x) (h1 : x < 10) (l : List SrcPos) :
    pureVal (mX L (mAt u b c)) M (digitV l) = some (48 + x) := by
  rw [pureVal, pv_rdV hT (mAt_v u b c) (declVol_mAt (.inr (.inl rfl))) hc]
  simp (config := { decide := true }) [intTy, arithIntOf, Ast.Expr.ty, pureVal, QualType.ty, QualType.quals]
  exact intArith_add_signed ⟨by omega, by omega⟩
end

section
variable {L : Linked} {u : Nat} {b c : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- `at == 12`, in `mAt`. -/
theorem pv_atEq {x : Int} (hc : cellVal M c 8 true 8 = some x) (l : List SrcPos) :
    pureVal (mX L (mAt u b c)) M
      (.mk (.cmp .eq (.signed 64) (rdAt l[0]! l[1]!) (cL 12 l[2]! l[3]!) false) tI .rvalue l[4]!) =
      some (if x = 12 then 1 else 0) := by
  rw [pureVal, pv_rdAt hT hc]
  have h12 : pureVal (mX L (mAt u b c)) M (cL 12 l[2]! l[3]!) = some 12 := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [convInt_long hT (by decide) (by decide)]
  rw [h12]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]

/-- `-1`, converted to `long`. -/
theorem pv_negOne (l₅ l₆ l₇ : SrcPos) :
    pureVal (mX L (mAt u b c)) M
      (.mk (.conv .usualArith (.mk (.unary .neg (.signed 32) (.mk (.intConst 1) tI .rvalue l₅)) tI .rvalue l₆)
        false false) tL .rvalue l₇) = some (-1) := by
  simp (config := { decide := true }) only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
    ↓reduceIte, arithIntOf, intUnary, checkS, Option.map_some]
  rw [convInt_long hT (by decide) (by decide)]
end

end TrackerTheorems.Ptrdiff
