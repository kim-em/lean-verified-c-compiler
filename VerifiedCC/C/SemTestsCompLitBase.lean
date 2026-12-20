/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR1Base
import VerifiedCC.C.SemTestsStructs

/-!
# Fixtures of `SemTestsCompLit.lean` that prove no step

The compound literals' activation, blocks and memories, and the lemmas
about their slots, kept apart from the tests of `SemTestsCompLit.lean`, so
that a test importing them is not behind a test there that a mutation
breaks first (scripts/mutation_check.py runs a mutant's named test only
once its imports build). No proof here is of a compound literal's step
(`Red.litStore` and the others) or of a call's entry (`BindParams`).
-/

namespace VerifiedCC.C.SemTestsCompLit

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy ex)
open VerifiedCC.C.SemTestsR1 (aligned_of ptrTy)

/-! ### Compound literals -/

def litName : String := "__compound_literal.0"

/-- The literal's object, of type `ty`. -/
def lvOf (ty : QualType) : LocalVar := { name := litName, type := ty, align := 8, loc := default }
def iLv : LocalVar := { name := "i", type := intTy, align := 4, loc := default }

/-- The activation: the literal's object in block 0, `i` in block 1. -/
def actOf (ty : QualType) : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := #[lvOf ty, iLv], body := .null },
    locals := fun x => if x = litName then some 0 else if x = "i" then some 1 else none, va := none }

/-- The unit has the structures of `SemTestsStructs` (`struct pt` at 0). -/
def LS : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [SemTestsStructs.P] }

def XL (ty : QualType) : Ctx := { L := LS, act := actOf ty }

/-- The literal's block, holding `bytes`: of the declared type `ty` in
unit 0 of `L`, as `AllocLocals` gives it, of `ty`'s `size`, aligned to
`al` (by default 8, `lvOf`'s), read-only unless `w` (a `const` literal),
with the volatile bytes `vol`. -/
def litBlk (ty : QualType) (size : Nat) (bytes : Nat → AByte) (w : Bool := true) (L : Linked := LS)
    (al : Nat := 8) (vol : List (Nat × Nat) := []) : Block :=
  { size, align := al, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object w, volatile := vol, owner := .unit, ty := L.declTy 0 ty }

/-- `i`, block 1: an `int` of unit 0 of `L`, holding 0. -/
def iBlk (L : Linked := LS) : Block :=
  { size := 4, align := 4, contents := fun _ => .int 0, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, volatile := [], owner := .unit, ty := L.declTy 0 intTy }

/-- Block 0, the literal's `b0`; block 1, `i`. -/
def memOf (b0 : Block) (L : Linked := LS) : Mem :=
  { blocks := fun b => if b = 0 then some b0 else if b = 1 then some (iBlk L) else none,
    next := 2, clock := 2, retMasks := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The fresh literal of type `ty` (`size` bytes, indeterminate, see
`litBlk`) in block 0, and `i` in block 1. -/
def litMem (ty : QualType) (size : Nat) (w : Bool := true) (L : Linked := LS) (al : Nat := 8)
    (vol : List (Nat × Nat) := []) : Mem :=
  memOf (litBlk ty size (fun _ => .undef) w L al vol) L

def litN (steps : Array InitStep) : ExprNode := .compoundLit litName steps
def litSrc (ty : QualType) (steps : Array InitStep) : RExpr := .src (.mk (litN steps) ty .lvalue default)

def seven : Ast.Expr := ex (.intConst 7)
/-- The store of `(int){7}`. -/
def st7 : InitStep := .store #[] seven
def int2Ty : QualType := .mk (.array intTy (.fixed 2)) {} none
def constIntTy : QualType := .mk (.int .int) { const := true } none
def volIntTy : QualType := .mk (.int .int) { volatile := true } none
def ptrPtrTy : QualType := .mk (.pointer ptrTy) {} none

theorem al4 (ty : QualType) (n : Nat) (w : Bool) : Mem.Aligned (litMem ty n w) (.blk 0 0) 4 :=
  aligned_of _ 0 _ 0 4 rfl ⟨2, rfl⟩ (by decide)

/-- Steps that store no assignment assign no range temporary
(`RangeTemp`). -/
theorem noRange (steps : List InitStep)
    (h : ∀ st ∈ steps, ∀ p e, st = .store p e → ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) :
    ¬ RangeTemp steps := by
  rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
  exact h _ (List.mem_of_getElem? hi) _ _ rfl _ _ _ _ _ rfl

theorem noRange1 (st : InitStep)
    (h : ∀ p e, st = .store p e → ∀ l r ty cat loc, e ≠ .mk (.assign l r) ty cat loc) : ¬ RangeTemp [st] :=
  noRange _ fun st' hm => by simp at hm; subst hm; exact h

theorem noAssign_seven : ∀ l r ty cat loc, seven ≠ .mk (.assign l r) ty cat loc := by
  intro l r ty cat loc h; cases h

/-- The slot of a pending step of the literal of type `ty` whose value
is not held (`litOpen`). -/
abbrev op1 (ty : QualType) : RExpr := litOpen litName ty

theorem slots_nil {x : String} {ty : QualType} : LitSlots x ty [] := fun _ h => nomatch h

theorem slots_open {x : String} {ty : QualType} {hs : List RExpr} (h : LitSlots x ty hs) :
    LitSlots x ty (litOpen x ty :: hs) := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl rfl
  · exact h r hr

theorem slots_val {x : String} {ty : QualType} {hs : List RExpr} {v : Val} (h : LitSlots x ty hs) :
    LitSlots x ty (.val v [] :: hs) := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr ⟨v, rfl⟩
  · exact h r hr

/-- The slots of steps none of whose values is held. -/
theorem slots_lit (x : String) (ty : QualType) (steps : List InitStep) : LitSlots x ty (litSlots x ty steps) := by
  intro r hr
  simp only [litSlots, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact .inl rfl

end VerifiedCC.C.SemTestsCompLit
