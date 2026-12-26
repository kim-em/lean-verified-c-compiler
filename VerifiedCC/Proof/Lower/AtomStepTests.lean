/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomStep
import VerifiedCC.Proof.Lower.SimStmtInit

/-!
# Tests of the atomic heads' steps and of an `_Atomic` initialisation

Regressions for docs/design/ATOMICS.md, A5-4b:

- an `_Atomic` subobject's initialiser is matched at its non-atomic view
  (`Frontend.Typed.atomBase`): C's access of `_Atomic int` is the `int`'s chunk at the
  atomic type's alignment (`accessOf_initTyA`), and of `_Atomic _Bool`
  the `.bool` chunk, which initialises as the lowered unsigned byte; an
  atomic type whose size is not its base's has no alignment (C's
  `atomicScalarOk`), so no initialiser of it is related;
- the conversion before an integer read-modify-write's `armw` (the
  `set` whose step `lcStep_set` takes apart): an `InstrStep` of it on an
  integer operand (the stutter's step), none on `.undef`;
- an operate-then-fetch read-modify-write's new value through its three
  `set`s (`armwNew_setsTo`): on an `unsigned char` holding 255, plus 1,
  the old value 255 promoted to `int`, the sum 256, and the new value
  `0`, its conversion back, each intermediate value pinned.

An `_Atomic` type whose recorded alignment exceeds its base's is
initialised at the atomic alignment; `_Atomic float` and `_Atomic double`
at their formats' chunks at the floats flag only.
-/

namespace VerifiedCC.Proof.Lower.AtomStepTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Frontend

/-! ### An `_Atomic` subobject's initialisation -/

def aIntQ : QualType := .mk (.atomic (.int .int) 4 4) {} none
def aBoolQ : QualType := .mk (.atomic (.int .bool) 1 1) {} none
/-- An `_Atomic int` of size 8: not its base's size, so no alignment. -/
def aIntBadQ : QualType := .mk (.atomic (.int .int) 8 8) {} none

/-- The view of `_Atomic int` is `int`, which `initTy` admits; the
atomic type itself it does not. -/
example : initTy #[] false (Typed.atomBase aIntQ) = true ∧ initTy #[] false aIntQ = false := by decide

/-- C initialises an `_Atomic int` at the `int`'s chunk, at the atomic
type's alignment. -/
example : C.accessOf Target.x86_64_linux #[] aIntQ = some (.int 4 true, 4) := by decide

example : ∃ c, C.accessOf Target.x86_64_linux #[] aIntQ = some (c, 4) ∧ ChunkR c (.int .b32 true) :=
  accessOf_initTyA (fl := false) (by decide) (by decide) (by decide)

/-- `_Atomic _Bool`: C's `.bool` chunk, related to the lowered unsigned
byte. -/
example : ∃ c, C.accessOf Target.x86_64_linux #[] aBoolQ = some (c, 1) ∧ ChunkR c (.int .b8 false) :=
  accessOf_initTyA (fl := false) (by decide) (by decide) (by decide)

example : C.accessOf Target.x86_64_linux #[] aBoolQ = some (.bool, 1) := by decide

/-- An atomic type whose size is not its base's has no alignment, and
no access: no initialiser of it is related (`FullRAt.init`). -/
example : C.alignOf Target.x86_64_linux #[] aIntBadQ.ty = none ∧ C.accessOf Target.x86_64_linux #[] aIntBadQ = none := by
  decide

/-- An `_Atomic int` recorded with alignment 8: C initialises it at 8,
not at the base's 4. -/
def aInt8Q : QualType := .mk (.atomic (.int .int) 4 8) {} none

example : C.accessOf Target.x86_64_linux #[] aInt8Q = some (.int 4 true, 8) := by decide

example : ∃ c, C.accessOf Target.x86_64_linux #[] aInt8Q = some (c, 8) ∧ ChunkR c (.int .b32 true) :=
  accessOf_initTyA (fl := false) (by decide) (by decide) (by decide)

/-- The lowering's `init` of it is at 8 too (`Lower.initStep` reads
`alignOfQ` of the atomic type), not at the base's 4. -/
example (st : LState) : alignOfQ Target.x86_64_linux #[] aInt8Q st = .ok (8, st) := rfl

example (st : LState) : alignOfQ Target.x86_64_linux #[] ⟨aInt8Q.ty.nonAtomic, {}, none⟩ st = .ok (4, st) := rfl

/-- `_Atomic double` and `_Atomic float`: at the floats flag, their
formats' chunks; without it, no view of them is admitted. -/
def aDblQ : QualType := .mk (.atomic (.float .double) 8 8) {} none
def aFltQ : QualType := .mk (.atomic (.float .float) 4 4) {} none

example : ∃ c, C.accessOf Target.x86_64_linux #[] aDblQ = some (c, 8) ∧ ChunkR c (.flt .f64) :=
  accessOf_initTyA (fl := true) (by decide) (by decide) (by decide)

example : ∃ c, C.accessOf Target.x86_64_linux #[] aFltQ = some (c, 4) ∧ ChunkR c (.flt .f32) :=
  accessOf_initTyA (fl := true) (by decide) (by decide) (by decide)

example : initTy #[] false (Typed.atomBase aDblQ) = false ∧ initTy #[] false (Typed.atomBase aFltQ) = false := by
  decide

/-- The non-atomic view of a type `initTy` admits at its own view is the
type (`initTy_atomBase` at `false`). -/
example : initTy #[] false (Typed.atomBase (.mk (.int .int) {} none)) = true :=
  initTy_atomBase (x := false) (by decide)

/-! ### The conversion before an `armw` -/

section
variable {G : Cfg.Ctx}

/-- An `unsigned` operand `1` in temporary 4, converted to `int` in 5. -/
def ρ₁ : Cfg.Temps := Cfg.Temps.init.set ⟨.int .b32 false, ⟨4⟩⟩ (.int 1)
def conv1 : Instr := .set (⟨5⟩ : Temp (.int .b32 true)) (.conv (.temp (⟨4⟩ : Temp (.int .b32 false))))

/-- Of an integer operand the conversion steps: the stutter before the
`armw` (`armwOldArm`, `armwNewArm`). -/
example (m : C.Mem) : InstrStep G ρ₁ conv1 m (ρ₁.set ⟨.int .b32 true, ⟨5⟩⟩ (.int 1)) m :=
  .set (by simp [ρ₁, Expr.eval, Cfg.Temps.set, IR.asInt]; rfl)

/-- Of an operand `.undef` (temporary 4 of `Cfg.Temps.init`) the
conversion has no `InstrStep`: `lcStep_set`'s stuck case. -/
example (m : C.Mem) : ¬ ∃ ρ' m', InstrStep G Cfg.Temps.init conv1 m ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | set he => simp [Expr.eval, Cfg.Temps.init, IR.asInt] at he

end

/-! ### An operate-then-fetch new value -/

section
variable {G : Cfg.Ctx}

/-- An `unsigned char` object's old value 255, in temporary 4 (`n₂ + 1`
for `n₂ = 3`). -/
def ρ₂ : Cfg.Temps := Cfg.Temps.init.set ⟨.int .b8 false, ⟨4⟩⟩ (.int 255)

/-- The three `set`s compute the new value `0` in temporary 7: 255
promoted to `int`, plus 1 is 256, converted back to `unsigned char`. -/
example : SetsTo G ρ₂
    [.instr (.set (⟨5⟩ : Temp (.int .b32 true)) (.conv (.temp (⟨4⟩ : Temp (.int .b8 false))))),
      .instr (.set (⟨6⟩ : Temp (.int .b32 true)) (.bin .add (.temp ⟨5⟩) (.const 1))),
      .instr (.set (⟨7⟩ : Temp (.int .b8 false)) (.conv (.temp (⟨6⟩ : Temp (.int .b32 true)))))]
    (.int .b8 false) 7 (.int 0) := by
  have h := armwNew_setsTo (G := G) (ρ₁ := ρ₂) (n₂ := 3) (w := .b8) (s := false) (wc := .b32) (sc := true)
    (wv := .b32) (sv := true) (op := .add) (ev := .const 1) (er := .bin .add (.temp ⟨5⟩) (.const 1))
    (xi := 255) (yb := 1) (zc := 256) (.bin rfl rfl) (by simp [ρ₂, Expr.eval, Cfg.Temps.set])
    (by simp [Expr.eval]; decide) (by decide)
  have h0 : convTo Bits.b8 false 256 = 0 := by decide
  rw [h0] at h
  exact h

/-- The intermediate values: 255 promoted to `int` in temporary 5, the
sum 256 in temporary 6 (not truncated), and the conversion back `0`. -/
example : (Expr.conv (.temp (⟨4⟩ : Temp (.int .b8 false))) : Expr (.int .b32 true)).eval G ρ₂ = some (.int 255) ∧
    (Expr.bin .add (.temp (⟨5⟩ : Temp (.int .b32 true))) (.const 1)).eval G
      (ρ₂.set ⟨.int .b32 true, ⟨5⟩⟩ (.int 255)) = some (.int 256) ∧
    (Expr.conv (.temp (⟨6⟩ : Temp (.int .b32 true))) : Expr (.int .b8 false)).eval G
      ((ρ₂.set ⟨.int .b32 true, ⟨5⟩⟩ (.int 255)).set ⟨.int .b32 true, ⟨6⟩⟩ (.int 256)) = some (.int 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ρ₂, Expr.eval, Cfg.Temps.set, IR.asInt] <;> decide

end

end VerifiedCC.Proof.Lower.AtomStepTests
