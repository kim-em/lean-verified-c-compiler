/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.ModelOnly

/-!
# Tests of the model-only classification

`Proof/Opt/ModelOnly.lean`. Each case of the genuine list is genuine (its
C17 clause beside it), and the cases it leaves out are not: the same
operator on an indeterminate, partly indeterminate or out-of-range
operand, a signed
left shift of a negative value or into the sign bit by an in-range
count, signed
`INT_MIN % -1`, and a floating-to-integer conversion of a NaN. On a
state: each listed reason is genuine through an instruction; an
instruction whose operand has a genuine failure is genuine,
has a step into undefined behaviour and steps only there; the same
instruction on an indeterminate temporary is model-only; a branch is
genuine through its condition or its taken edge only; and call and jump
arguments and returned values count. A `dynAlloc` of a declared slot or
an `alloca` whose size is `1 / 0`, and a `dynAlloc` of a valid size with
a dimension `1 / 0`, is genuine and steps into `.wrong`; one
whose size is indeterminate, `x / 0` with `x` indeterminate, or
unplaceable, or of a valid size with an indeterminate dimension or with
integer dimensions of the wrong size, steps into `.wrong` and is
model-only; an undeclared slot's
`dynAlloc` has no step.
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
example : ExprUB X ρ (.bin .add (i32 2147483647) (i32 1)) := .bin rfl rfl (by decide) (by decide) (.add (by decide))
/-- `INT_MIN - 1` (6.5p5). -/
example : ExprUB X ρ (.bin .sub (i32 (-2147483648)) (i32 1)) := .bin rfl rfl (by decide) (by decide) (.sub (by decide))
/-- `65536 * 65536` (6.5p5). -/
example : ExprUB X ρ (.bin .mul (i32 65536) (i32 65536)) := .bin rfl rfl (by decide) (by decide) (.mul (by decide))
/-- `INT_MIN / -1` (6.5p5). -/
example : ExprUB X ρ (.bin .div (i32 (-2147483648)) (i32 (-1))) := .bin rfl rfl (by decide) (by decide) (.divOvf (by decide) (by decide))
/-- `1 / 0`, signed and unsigned (6.5.5p5). -/
theorem div_zero : ExprUB X ρ (.bin .div (i32 1) (i32 0)) := .bin rfl rfl (by decide) (by decide) .divZero
example : ExprUB X ρ (.bin .div (u32 1) (u32 0)) := .bin rfl rfl (by decide) (by decide) .divZero
/-- `1 % 0`, signed and unsigned (6.5.5p5). -/
example : ExprUB X ρ (.bin .rem (i32 1) (i32 0)) := .bin rfl rfl (by decide) (by decide) .remZero
example : ExprUB X ρ (.bin .rem (u32 1) (u32 0)) := .bin rfl rfl (by decide) (by decide) .remZero
/-- `-INT_MIN` (6.5p5). -/
example : ExprUB X ρ (.un .neg (i32 (-2147483648))) := .neg rfl (by decide) (by decide)
/-- `1 << 32`, `1 >> 32` and `1 << -1` (6.5.7p3). -/
example : ExprUB X ρ (.shift .shl (i32 1) (i32 32)) := .shift rfl rfl (by decide) (by decide) (by decide)
example : ExprUB X ρ (.shift .shr (u32 1) (i32 32)) := .shift rfl rfl (by decide) (by decide) (by decide)
example : ExprUB X ρ (.shift .shl (i32 1) (i32 (-1))) := .shift rfl rfl (by decide) (by decide) (by decide)
/-- Inside an operand, beside an indeterminate one: `x + (1 / 0)`. -/
example : ExprUB X ρ (.bin .add (.temp tx) (.bin .div (i32 1) (i32 0))) :=
  .binR (div_zero X _)

/-- A size: an unsigned 64-bit constant. -/
def sz (v : Int) : Expr .size := .const (BitVec.ofInt 64 v)

/-- A dynamic allocation whose size divides by zero, `dynAlloc s (1 / 0)`
or `alloca (1 / 0)` (6.5.5p5), is genuine (milestone 9). -/
example (gs : List Cfg.Unit) (s : SlotId) (body : List Inst) (term : Term) (a : Act) (stk : List Frame) (m : C.Mem) :
    Genuine gs (.run (.dynAlloc s (.bin .div (sz 1) (sz 0)) [(.bin .div (sz 1) (sz 0))] :: body) term a stk m) :=
  .inl (.bin rfl rfl (by decide) (by decide) .divZero)
/-- A valid size with a dimension that divides by zero, `dynAlloc s 8
[1 / 0]` (6.5.5p5), is genuine too. -/
example (gs : List Cfg.Unit) (s : SlotId) (body : List Inst) (term : Term) (a : Act) (stk : List Frame) (m : C.Mem) :
    Genuine gs (.run (.dynAlloc s (sz 8) [(.bin .div (sz 1) (sz 0))] :: body) term a stk m) :=
  .inr ⟨_, List.mem_singleton_self _, .bin rfl rfl (by decide) (by decide) .divZero⟩
example (gs : List Cfg.Unit) (x : Temp .ptr) (body : List Inst) (term : Term) (a : Act) (stk : List Frame) (m : C.Mem) :
    Genuine gs (.run (.alloca x (.bin .div (sz 1) (sz 0)) :: body) term a stk m) :=
  .bin rfl rfl (by decide) (by decide) .divZero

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

/-- The same on a partly indeterminate (`mixed`) operand. -/
theorem mixed_div_not (bs : List C.AByte) (h : ρ ⟨_, tx⟩ = .mixed bs) :
    ¬ ExprUB X ρ (.bin .div (.temp tx) (i32 0)) := by
  intro hu
  cases hu with
  | bin ha => simp [Expr.eval, h] at ha
  | binL ha => cases ha
  | binR hb => cases hb

/-- A signed left shift of a negative value by an in-range count,
`-1 << 1`: undefined in C17 (6.5.7p4), but defined in the admitted GCC
profile (docs/C-SEMANTICS.md, c17-137), so not listed. -/
theorem neg_shl_not : ¬ ExprUB X ρ (.shift .shl (i32 (-1)) (i32 1)) := by
  intro hu
  cases hu with
  | shift ha hb _ _ hn =>
    simp only [Expr.eval, i32, constVal, Option.some.injEq, C.Val.int.injEq] at hb
    subst hb
    revert hn; decide
  | shiftL ha => cases ha
  | shiftR hb => cases hb

/-- An operand outside its type's range (a hand-built `.cint` temporary
holding 2147483648) is no witness: `x / 0` on it is not genuine. -/
theorem out_of_range_not (h : ρ ⟨_, tx⟩ = .int 2147483648) : ¬ ExprUB X ρ (.bin .div (.temp tx) (i32 0)) := by
  intro hu
  cases hu with
  | bin ha _ hx =>
    simp only [Expr.eval, h, Option.some.injEq, C.Val.int.injEq] at ha
    subst ha
    exact absurd hx (by decide)
  | binL ha => cases ha
  | binR hb => cases hb

/-! The shift's width is its left operand's: a 64-bit `1` shifted by a
32-bit count of 64 is genuine, and by 32 is not (6.5.7p3). -/

def i64 (v : Int) : Expr (.int .b64 true) := .const (BitVec.ofInt 64 v)

example : ExprUB X ρ (.shift .shl (i64 1) (i32 64)) := .shift rfl rfl (by decide) (by decide) (by decide)

theorem shl64_32_not : ¬ ExprUB X ρ (.shift .shl (i64 1) (i32 32)) := by
  intro hu
  cases hu with
  | shift ha hb _ _ hn =>
    simp only [Expr.eval, i32, constVal, Option.some.injEq, C.Val.int.injEq] at hb
    subst hb
    revert hn; decide
  | shiftL ha => cases ha
  | shiftR hb => cases hb

theorem out_of_range_right_not (h : ρ ⟨_, tx⟩ = .int (2 ^ 40)) : ¬ ExprUB X ρ (.bin .add (i32 1) (.temp tx)) := by
  intro hu
  cases hu with
  | bin _ hb _ hy =>
    simp only [Expr.eval, h, Option.some.injEq, C.Val.int.injEq] at hb
    subst hb
    exact absurd hy (by decide)
  | binL ha => cases ha
  | binR hb => cases hb

/-- Out-of-range operands in the other guarded positions are no
witnesses either: a shift count, a shifted value, a negated value. -/
theorem out_of_range_count_not (h : ρ ⟨_, tx⟩ = .int (-2 ^ 40)) : ¬ ExprUB X ρ (.shift .shl (i32 1) (.temp tx)) := by
  intro hu
  cases hu with
  | shift _ hb _ hy =>
    simp only [Expr.eval, h, Option.some.injEq, C.Val.int.injEq] at hb
    subst hb
    exact absurd hy (by decide)
  | shiftL ha => cases ha
  | shiftR hb => cases hb

theorem out_of_range_shifted_not (h : ρ ⟨_, tx⟩ = .int (2 ^ 40)) : ¬ ExprUB X ρ (.shift .shl (.temp tx) (i32 40)) := by
  intro hu
  cases hu with
  | shift ha _ hx =>
    simp only [Expr.eval, h, Option.some.injEq, C.Val.int.injEq] at ha
    subst ha
    exact absurd hx (by decide)
  | shiftL ha => cases ha
  | shiftR hb => cases hb

theorem out_of_range_neg_not (h : ρ ⟨_, tx⟩ = .int (-2 ^ 40)) : ¬ ExprUB X ρ (.un .neg (.temp tx)) := by
  intro hu
  cases hu with
  | neg ha hx =>
    simp only [Expr.eval, h, Option.some.injEq, C.Val.int.injEq] at ha
    subst ha
    exact absurd hx (by decide)
  | un ha => cases ha

/-- A signed left shift into the sign bit by an in-range count,
`1 << 31`: undefined in C17 (6.5.7p4), defined by GCC (c17-137), so not
listed. -/
theorem shl_31_not : ¬ ExprUB X ρ (.shift .shl (i32 1) (i32 31)) := by
  intro hu
  cases hu with
  | shift ha hb _ _ hn =>
    simp only [Expr.eval, i32, constVal, Option.some.injEq, C.Val.int.injEq] at hb
    subst hb
    revert hn; decide
  | shiftL ha => cases ha
  | shiftR hb => cases hb

/-- Signed `INT_MIN % -1`: undefined in C11 and C17, not in C99's words. -/
theorem rem_overflow_not : ¬ ExprUB X ρ (.bin .rem (i32 (-2147483648)) (i32 (-1))) := by
  intro hu
  cases hu with
  | bin ha hb _ _ hr =>
    cases hr
    simp only [Expr.eval, i32, constVal, Option.some.injEq, C.Val.int.injEq] at hb
    exact absurd hb (by decide)
  | binL ha => cases ha
  | binR hb => cases hb

/-- A NaN converted to an integer: it has no integral part, so C17
6.3.1.4p1 gives it no value and it is undefined by omission (clause
4p2); the shipped profile takes ordinary C, not Annex F
(docs/PROFILE.md). Left out of the list by choice. -/
theorem ftoi_nan_not : ¬ ExprUB X ρ (.ftoi (w := .b32) (s := true) (.fconst (f := .f64) 0x7ff8000000000000)) := by
  intro hu
  cases hu with
  | ftoi ha => cases ha

/-! ## On states -/

variable (gs : List Cfg.Unit) (a : Act) (stk : List Frame) (m : C.Mem)

/-- `x := 1 / 0` is genuine, and its every step enters undefined
behaviour. -/
theorem div_zero_genuine : Genuine gs (.run [.op (.set tx (.bin .div (i32 1) (i32 0)))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, div_zero _ _⟩

example (E : C.EnvSpec) (log : List C.Event) (s' : State × List C.Event) (l : Option C.Event)
    (h : (Cfg.lts gs E).step (.run [.op (.set tx (.bin .div (i32 1) (i32 0)))] .trap a stk m, log) l s') :
    (Cfg.lts gs E).ub s' :=
  genuine_step (div_zero_genuine gs a stk m) h

/-- And it has such a step: into `.wrong`, by `Cfg.Step.opUB`. -/
example (E : C.EnvSpec) (log : List C.Event) :
    (Cfg.lts gs E).step (.run [.op (.set tx (.bin .div (i32 1) (i32 0)))] .trap a stk m, log) none (.wrong, log) :=
  ⟨.opUB rfl rfl (fun ⟨_, _, h⟩ => instrStep_none ⟨_, List.mem_singleton_self _, div_zero _ _⟩ h) (noAtomVol rfl) nofun, by simp⟩

/-- Each listed reason, through `Genuine` on an instruction: overflow of
`+` and `*`, `INT_MIN / -1`, `%` by zero, `-INT_MIN`, a count out of
range. -/
example : Genuine gs (.run [.op (.set tx (.bin .add (i32 2147483647) (i32 1)))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .bin rfl rfl (by decide) (by decide) (.add (by decide))⟩
example : Genuine gs (.run [.op (.set tx (.bin .sub (i32 (-2147483648)) (i32 1)))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .bin rfl rfl (by decide) (by decide) (.sub (by decide))⟩
example : Genuine gs (.run [.op (.set tx (.bin .mul (i32 65536) (i32 65536)))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .bin rfl rfl (by decide) (by decide) (.mul (by decide))⟩
example : Genuine gs (.run [.op (.set tx (.bin .div (i32 (-2147483648)) (i32 (-1))))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .bin rfl rfl (by decide) (by decide) (.divOvf (by decide) (by decide))⟩
example : Genuine gs (.run [.op (.set tx (.bin .rem (i32 1) (i32 0)))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .bin rfl rfl (by decide) (by decide) .remZero⟩
example : Genuine gs (.run [.op (.set tx (.un .neg (i32 (-2147483648))))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .neg rfl (by decide) (by decide)⟩
example : Genuine gs (.run [.op (.set tx (.shift .shl (i32 1) (i32 32)))] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, .shift rfl rfl (by decide) (by decide) (by decide)⟩

/-- And `x := 1 << 31` is not genuine. -/
example (log : List C.Event) : ModelOnly gs (.run [.op (.set tx (.shift .shl (i32 1) (i32 31)))] .trap a stk m, log) := by
  rintro ⟨e, he, hu⟩
  simp only [instrOps, List.mem_singleton] at he
  subst he
  exact shl_31_not _ _ hu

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
  .inl (div_zero _ _)

theorem indet_branch_modelOnly (e₁ e₂ : Edge) (log : List C.Event) (h : a.temps ⟨_, tx⟩ = .undef) :
    ModelOnly gs (.run [] (.branch (.temp tx) e₁ e₂) a stk m, log) := by
  rintro (hu | ⟨v, b, hv, hb, -⟩)
  · cases hu
  · simp only [Expr.eval, h, Option.some.injEq] at hv
    subst hv
    cases hb

/-- A branch whose untaken edge passes `1 / 0` is model-only (the
condition 1 takes the first edge); with the condition 0, taking that
edge, it is genuine. -/
def bad : Edge := ⟨0, [⟨_, .bin .div (i32 1) (i32 0)⟩]⟩
def good : Edge := ⟨0, []⟩

theorem untaken_modelOnly (log : List C.Event) :
    ModelOnly gs (.run [] (.branch (i32 1) good bad) a stk m, log) := by
  rintro (hu | ⟨v, b, hv, hb, x, hx, -⟩)
  · cases hu
  · simp only [Expr.eval, i32, constVal, Option.some.injEq] at hv
    subst hv
    simp only [C.truth, Option.some.injEq] at hb
    subst hb
    simp [good] at hx

example : Genuine gs (.run [] (.branch (i32 0) good bad) a stk m) :=
  .inr ⟨_, false, rfl, rfl, _, List.mem_singleton_self _, div_zero _ _⟩

/-- A call's argument, a jump's argument and a returned value. -/
example (dst : Option ATemp) (sig : Sig) :
    Genuine gs (.run [.op (.call dst (.direct ⟨"g", false⟩) sig [⟨_, .bin .div (i32 1) (i32 0)⟩])] .trap a stk m) :=
  ⟨_, List.mem_singleton_self _, div_zero _ _⟩
example : Genuine gs (.run [] (.jump bad) a stk m) := ⟨_, List.mem_singleton_self _, div_zero _ _⟩
example : Genuine gs (.run [] (.ret (some ⟨_, .bin .div (i32 1) (i32 0)⟩)) a stk m) := div_zero _ _

/-- A returned value's failure is genuine whatever the return frees first
(milestone 9's `first`): `ret (1 / 0) []` and `ret (1 / 0) [3]` alike
(C17 6.5.5p5; `retUB` is before any instance dies). -/
example : Genuine gs (.run [] (.ret (some ⟨_, .bin .div (i32 1) (i32 0)⟩) []) a stk m) ∧
    Genuine gs (.run [] (.ret (some ⟨_, .bin .div (i32 1) (i32 0)⟩) [3]) a stk m) := ⟨div_zero _ _, div_zero _ _⟩

/-! ### Dynamic allocations that fail without a listed reason

A size that is indeterminate, or that no placement holds (`2 ^ 64 - 1`
bytes, `Cfg/SemTests.lean`'s unplaceable fixture), makes a `dynAlloc` of
a declared slot and an `alloca` step into `.wrong` (`dynAllocUB`,
`allocaUB`), but neither is a listed case: the state is model-only. An
undeclared slot's `dynAlloc` has no step at all. -/

/-- A size temporary, and the unplaceable size. -/
def tn : Temp .size := ⟨1⟩
def szBig : Expr .size := sz (2 ^ 64 - 1)

theorem indet_size_not : ¬ ExprUB X ρ (.temp tn) := fun hu => by cases hu
theorem big_size_not : ¬ ExprUB X ρ szBig := fun hu => by cases hu

/-- A `dynAlloc` none of whose operands has a listed failure is not
genuine. -/
theorem dyn_not {gs : List Cfg.Unit} {a : Act} {stk : List Frame} {m : C.Mem} {s : SlotId} {n : Expr .size}
    {dims : List (Expr .size)} {body : List Inst} {term : Term} (hn : ¬ ExprUB (a.ctx gs) a.temps n)
    (hd : ∀ e ∈ dims, ¬ ExprUB (a.ctx gs) a.temps e) : ¬ Genuine gs (.run (.dynAlloc s n dims :: body) term a stk m) :=
  fun h => h.elim hn fun ⟨e, he, hu⟩ => hd e he hu

/-- No placement holds a block of `2 ^ 64 - 1` bytes, of either kind. -/
theorem big_unplaceable (w : Bool) {n : Int} (hn : instrSem.eval (a.ctx gs) a.temps szBig = some (.int n))
    (pl : C.BlockId → Nat) {ty : C.DeclTy} (hpl : C.Mem.Consistent (allocDyn m n (.object w) ty).1 pl) : False := by
  simp only [instrSem, szBig, sz, Expr.eval, constVal, Option.some.injEq, C.Val.int.injEq] at hn
  subst hn
  have := (hpl.1 m.next _ (by simp [allocDyn, C.Mem.alloc, C.Mem.update]; rfl)).2.2.1.2.1
  simp only [C.vlaBytes, C.Mem.addrBound, DynDecl.align] at this
  revert this; decide

variable (E : C.EnvSpec) (log : List C.Event)

/-- `dynAlloc s x`, `s` declared, `x` indeterminate: model-only, and a
step into `.wrong`. -/
example (s : SlotId) (d : DynDecl) (hd : a.fn.dynDecl s = some d) (h : a.temps ⟨_, tn⟩ = .undef) :
    ModelOnly gs (.run [.dynAlloc s (.temp tn) [.temp tn]] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.dynAlloc s (.temp tn) [.temp tn]] .trap a stk m, log) none (.wrong, log) :=
  ⟨dyn_not (indet_size_not _ _) (by simp [indet_size_not]), .dynAllocUB hd (fun ⟨_, _, _, he, _⟩ => by
    simp [instrSem, Expr.eval, h] at he), by simp⟩

/-- `dynAlloc s (2 ^ 64 - 1)`, `s` declared: model-only, and a step into
`.wrong`. -/
example (s : SlotId) (d : DynDecl) (hd : a.fn.dynDecl s = some d) :
    ModelOnly gs (.run [.dynAlloc s szBig [szBig]] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.dynAlloc s szBig [szBig]] .trap a stk m, log) none (.wrong, log) :=
  ⟨dyn_not (big_size_not _ _) (by simp [big_size_not]), .dynAllocUB hd (fun ⟨_, _, _, he, _, _, pl, hpl⟩ =>
    big_unplaceable gs a m _ he pl hpl), by simp⟩

/-- `x := alloca(y)`, `y` indeterminate: model-only, and a step into
`.wrong`. -/
example (x : Temp .ptr) (h : a.temps ⟨_, tn⟩ = .undef) :
    ModelOnly gs (.run [.alloca x (.temp tn)] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.alloca x (.temp tn)] .trap a stk m, log) none (.wrong, log) :=
  ⟨indet_size_not _ _, .allocaUB (fun ⟨_, he, _⟩ => by simp [instrSem, Expr.eval, h] at he), by simp⟩

/-- `x := alloca(2 ^ 64 - 1)`: model-only, and a step into `.wrong`. -/
example (x : Temp .ptr) :
    ModelOnly gs (.run [.alloca x szBig] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.alloca x szBig] .trap a stk m, log) none (.wrong, log) :=
  ⟨big_size_not _ _, .allocaUB (fun ⟨_, he, pl, hpl⟩ => big_unplaceable gs a m _ he pl hpl), by simp⟩

/-- A size that divides by zero, `1 / 0`, and one that divides an
indeterminate `x` by zero. -/
def szDiv0 : Expr .size := .bin .div (sz 1) (sz 0)
def szIndetDiv0 : Expr .size := .bin .div (.temp tn) (sz 0)

theorem szDiv0_genuine : ExprUB X ρ szDiv0 := .bin rfl rfl (by decide) (by decide) .divZero

/-- `x / 0`, `x` indeterminate, is not genuine (as `indet_div_not`). -/
theorem indet_sz_div_not (h : ρ ⟨_, tn⟩ = .undef) : ¬ ExprUB X ρ szIndetDiv0 := by
  intro hu
  cases hu with
  | bin ha => simp [Expr.eval, h] at ha
  | binL ha => cases ha
  | binR hb => cases hb

/-- `dynAlloc s (1 / 0)`, `s` declared: genuine, and it has a step, into
`.wrong` (`dynAllocUB`): the instruction is not stuck. -/
example (s : SlotId) (d : DynDecl) (hd : a.fn.dynDecl s = some d) :
    Genuine gs (.run [.dynAlloc s szDiv0 [szDiv0]] .trap a stk m) ∧
      (Cfg.lts gs E).step (.run [.dynAlloc s szDiv0 [szDiv0]] .trap a stk m, log) none (.wrong, log) :=
  ⟨.inl (szDiv0_genuine _ _), .dynAllocUB hd (fun ⟨_, _, _, he, _⟩ => by
    simp only [instrSem, (szDiv0_genuine _ _).eval_none] at he; cases he), by simp⟩

/-- `dynAlloc s 8 [1 / 0]`, `s` declared: the size is valid and the
dimension divides by zero (6.5.5p5): genuine, and a step into `.wrong`
(`dynAllocUB`, the dimension has no value). -/
example (s : SlotId) (d : DynDecl) (hd : a.fn.dynDecl s = some d) :
    Genuine gs (.run [.dynAlloc s (sz 8) [szDiv0]] .trap a stk m) ∧
      (Cfg.lts gs E).step (.run [.dynAlloc s (sz 8) [szDiv0]] .trap a stk m, log) none (.wrong, log) :=
  ⟨.inr ⟨_, List.mem_singleton_self _, szDiv0_genuine _ _⟩, .dynAllocUB hd (fun ⟨_, _, _, _, hds, _⟩ => by
    rw [evalDims_none (ev := instrSem.eval (a.ctx gs) a.temps) (List.mem_singleton_self _)
      (show instrSem.eval (a.ctx gs) a.temps szDiv0 = none from (szDiv0_genuine (a.ctx gs) a.temps).eval_none)] at hds; cases hds), by simp⟩

/-- `dynAlloc s 8 [x]`, `s` declared, `x` indeterminate: the size is
valid and the dimension has no integer value: model-only, and a step
into `.wrong`. -/
example (s : SlotId) (d : DynDecl) (hd : a.fn.dynDecl s = some d) (h : a.temps ⟨_, tn⟩ = .undef) :
    ModelOnly gs (.run [.dynAlloc s (sz 8) [.temp tn]] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.dynAlloc s (sz 8) [.temp tn]] .trap a stk m, log) none (.wrong, log) :=
  ⟨dyn_not (fun hu => by cases hu) (by simp [indet_size_not]), .dynAllocUB hd (fun ⟨_, _, _, _, hds, _⟩ => by
    simp [evalDims, instrSem, Expr.eval, h] at hds), by simp⟩

/-- `dynAlloc s 8 [3]`, `s` declared with the default template
`unsigned char[•]`: integer operands, but `unsigned char[3]` is not of
8 bytes (`dynSnap`): model-only (a shape mismatch is not a listed
failure), and a step into `.wrong`. -/
example (s : SlotId) (hd : a.fn.dynDecl s = some { id := s }) (ht : a.fn.tables = {}) :
    ModelOnly gs (.run [.dynAlloc s (sz 8) [sz 3]] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.dynAlloc s (sz 8) [sz 3]] .trap a stk m, log) none (.wrong, log) :=
  ⟨dyn_not (fun hu => by cases hu) (by simp; intro hu; cases hu), .dynAllocUB hd (fun ⟨_, _, _, hn, hds, hsn, _⟩ => by
    simp only [instrSem, sz, Expr.eval, constVal, Option.some.injEq, C.Val.int.injEq] at hn
    simp only [evalDims, instrSem, sz, Expr.eval, constVal] at hds
    cases hn; cases hds; rw [ht] at hsn
    have h0 : dynSnap ({} : ObjTables) DynDecl.bytes [3] 8 = none := by decide
    change dynSnap ({} : ObjTables) DynDecl.bytes [3] 8 = some _ at hsn
    rw [h0] at hsn; cases hsn), by simp⟩

/-- `x := alloca(1 / 0)`: genuine, and a step into `.wrong` (`allocaUB`). -/
example (x : Temp .ptr) :
    Genuine gs (.run [.alloca x szDiv0] .trap a stk m) ∧
      (Cfg.lts gs E).step (.run [.alloca x szDiv0] .trap a stk m, log) none (.wrong, log) :=
  ⟨szDiv0_genuine _ _, .allocaUB (fun ⟨_, he, _⟩ => by
    simp only [instrSem, (szDiv0_genuine _ _).eval_none] at he; cases he), by simp⟩

/-- `dynAlloc s (x / 0)`, `s` declared, `x` indeterminate: model-only (a
classifier that took every dynamic `_ / 0` as genuine would not), and a
step into `.wrong`; beside it, `1 / 0` above is genuine. -/
example (s : SlotId) (d : DynDecl) (hd : a.fn.dynDecl s = some d) (h : a.temps ⟨_, tn⟩ = .undef) :
    ModelOnly gs (.run [.dynAlloc s szIndetDiv0 [szIndetDiv0]] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.dynAlloc s szIndetDiv0 [szIndetDiv0]] .trap a stk m, log) none (.wrong, log) :=
  ⟨dyn_not (indet_sz_div_not _ _ h) (by simp [indet_sz_div_not _ _ h]), .dynAllocUB hd (fun ⟨_, _, _, he, _⟩ => by
    simp [instrSem, szIndetDiv0, Expr.eval, h, asInt] at he), by simp⟩

/-- `y := alloca(x / 0)`, `x` indeterminate: model-only, and a step into
`.wrong`. -/
example (y : Temp .ptr) (h : a.temps ⟨_, tn⟩ = .undef) :
    ModelOnly gs (.run [.alloca y szIndetDiv0] .trap a stk m, log) ∧
      (Cfg.lts gs E).step (.run [.alloca y szIndetDiv0] .trap a stk m, log) none (.wrong, log) :=
  ⟨indet_sz_div_not _ _ h, .allocaUB (fun ⟨_, he, _⟩ => by
    simp [instrSem, szIndetDiv0, Expr.eval, h, asInt] at he), by simp⟩

/-- The control: `dynAlloc s n` of an undeclared `s` has no step at all,
whatever `n`. -/
example (s : SlotId) (n : Expr .size) (hd : a.fn.dynDecl s = none) (l : Option C.Event) (s' : State × List C.Event) :
    ¬ (Cfg.lts gs E).step (.run [.dynAlloc s n [n]] .trap a stk m, log) l s' := by
  obtain ⟨s₁, _⟩ := s'
  rintro ⟨h, -⟩
  cases h with
  | dynAlloc _ hd' _ => rw [hd] at hd'; cases hd'
  | dynAllocUB hd' _ => rw [hd] at hd'; cases hd'

/-- An `alloc`, a `free` and the environment's states are never genuine. -/
example (ss : List SlotId) (log : List C.Event) : ModelOnly gs (.run [.alloc ss] .trap a stk m, log) := id
example (ss : List SlotId) (log : List C.Event) : ModelOnly gs (.run [.free ss] .trap a stk m, log) := id
example (log : List C.Event) : ModelOnly gs (.wait stk m, log) := id

end VerifiedCC.Proof.Opt.ModelOnlyTests
