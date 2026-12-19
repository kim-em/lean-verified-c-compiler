/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.ModelOnly

/-!
# Tests of the model-only classification

`Proof/Opt/ModelOnly.lean`. Each case of the genuine list is genuine (its
C17 clause beside it), and the cases it leaves out are not: the same
operator on an indeterminate operand, signed `INT_MIN % -1`, and a
floating-to-integer conversion of a NaN. On a state: an instruction
whose operand has a genuine failure is genuine and steps only into
undefined behaviour; the same instruction on an indeterminate temporary
is model-only.
-/

namespace VerifiedCC.Proof.Opt.ModelOnlyTests

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- A signed and an unsigned 32-bit constant. -/
def i32 (v : Int) : Expr .cint := .const (BitVec.ofInt 32 v)
def u32 (v : Int) : Expr (.int .b32 false) := .const (BitVec.ofInt 32 v)

/-- A signed 32-bit temporary. -/
def tx : Temp .cint := ⟨0⟩

variable (X : Ctx) (ρ : Temps)

/-! ## Each listed case is genuine -/

/-- `INT_MAX + 1` (6.5p5). -/
example : ExprUB X ρ (.bin .add (i32 2147483647) (i32 1)) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
/-- `INT_MIN - 1` (6.5p5). -/
example : ExprUB X ρ (.bin .sub (i32 (-2147483648)) (i32 1)) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
/-- `65536 * 65536` (6.5p5). -/
example : ExprUB X ρ (.bin .mul (i32 65536) (i32 65536)) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
/-- `INT_MIN / -1` (6.5p5). -/
example : ExprUB X ρ (.bin .div (i32 (-2147483648)) (i32 (-1))) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
/-- `1 / 0`, signed and unsigned (6.5.5p5). -/
example : ExprUB X ρ (.bin .div (i32 1) (i32 0)) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
example : ExprUB X ρ (.bin .div (u32 1) (u32 0)) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
/-- `1 % 0`, signed and unsigned (6.5.5p5). -/
example : ExprUB X ρ (.bin .rem (i32 1) (i32 0)) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
example : ExprUB X ρ (.bin .rem (u32 1) (u32 0)) := .bin rfl rfl (by decide) (by decide) (by decide) (by decide)
/-- `-INT_MIN` (6.5p5). -/
example : ExprUB X ρ (.un .neg (i32 (-2147483648))) := .neg rfl (by decide) (by decide)
/-- `1 << 32`, `1 >> 32` and `1 << -1` (6.5.7p3). -/
example : ExprUB X ρ (.shift .shl (i32 1) (i32 32)) := .shift rfl rfl (by decide) (by decide) (by decide)
example : ExprUB X ρ (.shift .shr (u32 1) (i32 32)) := .shift rfl rfl (by decide) (by decide) (by decide)
example : ExprUB X ρ (.shift .shl (i32 1) (i32 (-1))) := .shift rfl rfl (by decide) (by decide) (by decide)
/-- Inside an operand, beside an indeterminate one: `x + (1 / 0)`. -/
example : ExprUB X ρ (.bin .add (.temp tx) (.bin .div (i32 1) (i32 0))) :=
  .binR (.bin rfl rfl (by decide) (by decide) (by decide) (by decide))

/-! ## The cases left out are not -/

/-- The same division on an indeterminate operand, `x / 0` with `x`
indeterminate (`c17-147`'s kind), is not genuine. -/
theorem indet_div_not (h : ρ ⟨_, tx⟩ = .undef) : ¬ ExprUB X ρ (.bin .div (.temp tx) (i32 0)) := by
  intro hu
  cases hu with
  | bin ha => simp [Expr.eval, h] at ha
  | binL ha => cases ha
  | binR hb => cases hb

/-- The same overflow on an indeterminate operand: `x + 1`, `x`
indeterminate. -/
theorem indet_add_not (h : ρ ⟨_, tx⟩ = .undef) : ¬ ExprUB X ρ (.bin .add (.temp tx) (i32 1)) := by
  intro hu
  cases hu with
  | bin ha => simp [Expr.eval, h] at ha
  | binL ha => cases ha
  | binR hb => cases hb

/-- Signed `INT_MIN % -1`: undefined in C11 and C17, not in C99's words. -/
theorem rem_overflow_not : ¬ ExprUB X ρ (.bin .rem (i32 (-2147483648)) (i32 (-1))) := by
  intro hu
  cases hu with
  | bin ha hb _ _ _ hr =>
    simp only [Expr.eval, i32, constVal, Option.some.injEq, C.Val.int.injEq] at hb
    have := hr rfl
    subst this
    exact absurd hb (by decide)
  | binL ha => cases ha
  | binR hb => cases hb

/-- A NaN converted to an integer: unspecified under Annex F. -/
theorem ftoi_nan_not : ¬ ExprUB X ρ (.ftoi (w := .b32) (s := true) (.fconst (f := .f64) 0x7ff8000000000000)) := by
  intro hu
  cases hu with
  | ftoi ha => cases ha

/-! ## On states -/

variable (gs : List Cfg.Unit) (a : Act) (stk : List Frame) (m : C.Mem)

/-- `x := 1 / 0` is genuine, and its every step enters undefined
behaviour. -/
theorem div_zero_genuine : Genuine gs (.run [.op (.set tx (.bin .div (i32 1) (i32 0)))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .bin rfl rfl (by decide) (by decide) (by decide) (by decide)⟩

example (E : C.EnvSpec) (log : List C.Event) (s' : State × List C.Event) (l : Option C.Event)
    (h : (Cfg.lts gs E).step (.run [.op (.set tx (.bin .div (i32 1) (i32 0)))] .trap a stk m, log) l s') :
    (Cfg.lts gs E).ub s' :=
  genuine_step (div_zero_genuine gs a stk m) h

/-- `y := x / 0` with `x` indeterminate is model-only. -/
theorem indet_div_modelOnly (log : List C.Event) (h : a.temps ⟨_, tx⟩ = .undef) :
    ModelOnly gs (.run [.op (.set tx (.bin .div (.temp tx) (i32 0)))] .trap a stk m, log) := by
  rintro ⟨e, he, hu⟩
  simp only [instrOps, List.mem_singleton] at he
  subst he
  exact indet_div_not _ _ h hu

/-- A branch on `1 / 0` is genuine; one on an indeterminate temporary is
not. -/
example (e₁ e₂ : Edge) : Genuine gs (.run [] (.branch (.bin .div (i32 1) (i32 0)) e₁ e₂) a stk m) :=
  .inl (.bin rfl rfl (by decide) (by decide) (by decide) (by decide))

theorem indet_branch_modelOnly (e₁ e₂ : Edge) (log : List C.Event) (h : a.temps ⟨_, tx⟩ = .undef) :
    ModelOnly gs (.run [] (.branch (.temp tx) e₁ e₂) a stk m, log) := by
  rintro (hu | ⟨v, b, hv, hb, -⟩)
  · cases hu
  · simp only [Expr.eval, h, Option.some.injEq] at hv
    subst hv
    cases hb

/-- An `alloc`, a `free` and the environment's states are never genuine. -/
example (ss : List SlotId) (log : List C.Event) : ModelOnly gs (.run [.alloc ss] .trap a stk m, log) := id
example (ss : List SlotId) (log : List C.Event) : ModelOnly gs (.run [.free ss] .trap a stk m, log) := id
example (log : List C.Event) : ModelOnly gs (.wait stk m, log) := id

end VerifiedCC.Proof.Opt.ModelOnlyTests
