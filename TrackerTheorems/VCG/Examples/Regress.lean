/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic

/-! Regressions of the VCG's tactics: goal management (`c_first`,
`c_spine` keep the caller's other goals), a value given before its
operands are computed (`c_val`), unsigned `<<` and unary minus that wrap,
and `c_arith` on compound hypotheses. -/

universe u

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `c_side` closes the main goal while a sibling is open (unfocused). -/
example (p : Prop) (hp : p) : p ∧ p := by
  constructor
  c_side
  exact hp

/-- `c_spine` leaves the caller's other goals. -/
example (L : Linked) (A : Act) : ParamsOK L A [] [] [] ∧ True := by
  constructor
  c_spine
  trivial

/-- An `int` rvalue's type. -/
abbrev rgI : QualType := .mk (.int .int) {} none

/-- `0 == 0` and `!0` against a given value. -/
example (X : Ctx) (m : Mem) (l : SrcPos) :
    pureVal X m (.mk (.cmp .eq (.signed 32) (.mk (.intConst 0) rgI .rvalue l) (.mk (.intConst 0) rgI .rvalue l) false)
      rgI .rvalue l) = some 1 := by c_val

example (X : Ctx) (m : Mem) (l : SrcPos) :
    pureVal X m (.mk (.logNot (.mk (.intConst 0) rgI .rvalue l)) rgI .rvalue l) = some 1 := by c_val

/-- Unsigned `<<` out of range wraps (C17 6.5.7p4). -/
example : intArith .shl false 32 2147483648 1 = some 0 := by c_val

/-- Unsigned unary minus wraps (C17 6.5.3.3p3, reduced modulo 2^32 by
6.2.5p9). -/
example : intUnary .neg false 32 1 = some 4294967295 := by c_val

/-- `c_arith` uses hypotheses under `∧` and `∨`. -/
example (n : Int) (h : 1 ≤ n ∧ n < 4) : n ≤ 3 := by c_arith

example (n : Int) (h : n < 4 ∨ n = 4) : n ≤ 4 := by c_arith

/-- `0 ? 1 : 7` against a given value. -/
example (X : Ctx) (m : Mem) (l : SrcPos) :
    CS X m 7 (.src (.mk (.cond (.mk (.intConst 0) rgI .rvalue l) (.mk (.intConst 1) rgI .rvalue l)
      (.mk (.intConst 7) rgI .rvalue l)) rgI .rvalue l)) := by c_val

/-- An arithmetic conjunct of a mixed conjunction. -/
example (n : Int) (p : Prop) (h : n < 4 ∧ p) : n ≤ 3 := by c_arith

/-- A goal the simplification closes. -/
example (n : Nat) : ((n : Int)).toNat = n := by c_arith

/-- A bound in a conjunction gives `Fits` (an entry's `ParamsOK.consInt`). -/
example {d : Int} (hd : 0 ≤ d ∧ d ≤ 1) : Fits true 4 d := by c_side

/-- A constant reached by name. -/
def rgVid : Int := 29300

example : Fits true 4 rgVid := by c_side

/-- Signed `&` with a negative operand, unsigned `^` of 6 and 3, and
unsigned `~0`. -/
example : intArith .bitAnd true 32 (-1) 1 = some 1 := by c_val

example : intArith .bitXor false 32 6 3 = some 5 := by c_val

example : intUnary .bitNot false 8 0 = some 255 := by c_val

/-- `c_arith` keeps the caller's other goals. -/
example (n : Int) (p : Prop) (hp : p) (h : n < 4 ∧ p) : n ≤ 3 ∧ p := by
  constructor
  c_arith
  exact hp

/-- Bounds of an application that depends on a variable bound inside the
goal are not collected (the collector run on the binder itself), then
found once it is introduced. -/
example : ∃ j : Nat, j % 7 ≤ j := by
  c_mod_facts
  exact ⟨0, by decide⟩

example (n : Nat) : ∀ d : Nat, n % (d + 1) ≤ n := by intro d; c_arith

/-- A narrowing conversion checked against a given value, the target by
a hypothesis. -/
example (L : Linked) (hT : L.target = .x86_64_linux) : convInt L.target .uchar 300 = 44 := by c_val

example (L : Linked) (hT : L.target = .x86_64_linux) : convInt L.target .schar 128 = -128 := by c_val

/-- A given value that is a local variable (#1773): the equality retry and the `CS` retry run on
it as on any other given value. -/
example (x : Int) (hx : x = 44) : convInt .x86_64_linux .uchar 300 = x := by c_val

example (X : Ctx) (m : Mem) (x : Int) (r : RExpr) (h : CS X m 44 r) (hx : x = 44) : CS X m x r := by c_val

/-- A result hole of the user's. -/
example (X : Ctx) (m : Mem) (l : SrcPos) : ∃ v, pureVal X m (.mk (.intConst 1) rgI .rvalue l) = some v := by
  refine ⟨?v, ?_⟩
  rotate_left
  c_val

-- A value that differs: `c_val` fails with its own error, and no check
-- of its retry logs an error or admits a goal (they run without error
-- recovery and end in `c_done`, not `done`).
/--
error: c_val: no lemma gives the value in
  intArith ArithOp.add false 32 1 1 = some 3
-/
#guard_msgs in
example : intArith .add false 32 1 1 = some 3 := by
  c_val

/-- The retry does not admit a given value that differs (`0 ? 1 : 7`
against 8). -/
example (_X : Ctx) (_m : Mem) (_l : SrcPos) : True := by
  fail_if_success (have : CS _X _m 8 (.src (.mk (.cond (.mk (.intConst 0) rgI .rvalue _l)
    (.mk (.intConst 1) rgI .rvalue _l) (.mk (.intConst 7) rgI .rvalue _l)) rgI .rvalue _l)) := by c_val; c_done)
  trivial

/-- `x & 0` and `0 & x` for a symbolic `x`. -/
example (x : Int) : intArith .bitAnd true 32 x 0 = some 0 := by c_val

example (x : Int) : intArith .bitAnd false 32 0 x = some 0 := by c_val

/-- `int [3]` and `int *`. -/
abbrev rgA3 : QualType := .mk (.array rgI (.fixed 3)) {} none
abbrev rgPI : QualType := .mk (.pointer rgI) {} none

/-- `g[2]` for a global `int g[3]`: the decay's alignment computed, the
block's alignment taken from a hypothesis. -/
example (X : Ctx) (m : Mem) (P : Program) (gv : GlobalVar) (b : BlockId) (f : Nat → Int) (l : SrcPos)
    (hT : X.L.target = .x86_64_linux) (hu : X.L.units[X.act.unit]? = some P)
    (hres : X.L.resolve X.act.unit "g" = some b) (hA : IntsAt m b 0 4 true 3 f)
    (hg : P.globals.toList.find? (·.symbol == "g") = some gv) (hgt : gv.type = rgA3)
    (hal : ∀ blk, m.blocks b = some blk → 4 ∣ blk.align) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "g" none)) rgA3 .lvalue l) false false []) rgPI .rvalue l)
        (.mk (.intConst 2) rgI .rvalue l) 4 false) rgPI .rvalue l) true) rgI .lvalue l)
        false false []) rgI .rvalue l) = some (f 2) := by
  c_val

/-- `g[2]` with the block at a fixed address that 4 divides, its recorded
alignment only 1 (`BlkAligned`'s second case), given as written. -/
example (X : Ctx) (m : Mem) (P : Program) (gv : GlobalVar) (b : BlockId) (f : Nat → Int) (l : SrcPos)
    (hT : X.L.target = .x86_64_linux) (hu : X.L.units[X.act.unit]? = some P)
    (hres : X.L.resolve X.act.unit "g" = some b) (hA : IntsAt m b 0 4 true 3 f)
    (hg : P.globals.toList.find? (·.symbol == "g") = some gv) (hgt : gv.type = rgA3)
    (hfix : ∀ blk, m.blocks b = some blk → blk.align = 1 ∧ blk.addr = some 0x1000) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "g" none)) rgA3 .lvalue l) false false []) rgPI .rvalue l)
        (.mk (.intConst 2) rgI .rvalue l) 4 false) rgPI .rvalue l) true) rgI .lvalue l)
        false false []) rgI .rvalue l) = some (f 2) := by
  have hal : ∀ blk, m.blocks b = some blk → BlkAligned blk 4 := fun blk hb =>
    .inr ⟨0x1000, (hfix blk hb).2, by decide⟩
  c_val

/-- `g[2]` with the block at a fixed address that 16 divides, recorded
alignment 1: `BlkAligned blk 16` weakened to the decay's 4
(`BlkAligned.mono`), at the current memory. -/
example (X : Ctx) (m : Mem) (P : Program) (gv : GlobalVar) (b : BlockId) (f : Nat → Int) (l : SrcPos)
    (hT : X.L.target = .x86_64_linux) (hu : X.L.units[X.act.unit]? = some P)
    (hres : X.L.resolve X.act.unit "g" = some b) (hA : IntsAt m b 0 4 true 3 f)
    (hg : P.globals.toList.find? (·.symbol == "g") = some gv) (hgt : gv.type = rgA3)
    (hal : ∀ blk, m.blocks b = some blk → BlkAligned blk 16) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "g" none)) rgA3 .lvalue l) false false []) rgPI .rvalue l)
        (.mk (.intConst 2) rgI .rvalue l) 4 false) rgPI .rvalue l) true) rgI .lvalue l)
        false false []) rgI .rvalue l) = some (f 2) := by
  c_val

/-- The same with the table and `BlkAligned blk 16` known in the caller's
memory `m₀` only, carried through the frame. -/
example (L : Linked) (A : Act) (S : List Scope) (m₀ M : Mem) (P : Program) (gv : GlobalVar) (b : BlockId)
    (f : Nat → Int) (l : SrcPos) (hF : Fr L m₀ A S M)
    (hT : L.target = .x86_64_linux) (hu : L.units[A.unit]? = some P)
    (hres : L.resolve A.unit "g" = some b) (hA : IntsAt m₀ b 0 4 true 3 f)
    (hg : P.globals.toList.find? (·.symbol == "g") = some gv) (hgt : gv.type = rgA3)
    (hal : ∀ blk, m₀.blocks b = some blk → BlkAligned blk 16) :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "g" none)) rgA3 .lvalue l) false false []) rgPI .rvalue l)
        (.mk (.intConst 2) rgI .rvalue l) 4 false) rgPI .rvalue l) true) rgI .lvalue l)
        false false []) rgI .rvalue l) = some (f 2) := by
  c_val

/-- `g[2]` with the table and its block's alignment (16, stronger than
the decay's 4) known in the caller's memory `m₀` only, carried through
the frame. -/
example (L : Linked) (A : Act) (S : List Scope) (m₀ M : Mem) (P : Program) (gv : GlobalVar) (b : BlockId)
    (f : Nat → Int) (l : SrcPos) (hF : Fr L m₀ A S M)
    (hT : L.target = .x86_64_linux) (hu : L.units[A.unit]? = some P)
    (hres : L.resolve A.unit "g" = some b) (hA : IntsAt m₀ b 0 4 true 3 f)
    (hg : P.globals.toList.find? (·.symbol == "g") = some gv) (hgt : gv.type = rgA3)
    (hal : ∀ blk, m₀.blocks b = some blk → 16 ∣ blk.align) :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "g" none)) rgA3 .lvalue l) false false []) rgPI .rvalue l)
        (.mk (.intConst 2) rgI .rvalue l) 4 false) rgPI .rvalue l) true) rgI .lvalue l)
        false false []) rgI .rvalue l) = some (f 2) := by
  c_val

/-- Signed `/` and `%` by 1 of an in-range operand. -/
example (x : Int) (h0 : -2147483648 ≤ x) (h1 : x < 2147483648) : ∃ z, intArith .div true 32 x 1 = some z :=
  ⟨_, by c_val⟩

example (x : Int) (h0 : -2147483648 ≤ x) (h1 : x < 2147483648) : ∃ z, intArith .rem true 32 x 1 = some z :=
  ⟨_, by c_val⟩

/-- A comparison's value in a side condition. -/
example (x : Int) (h : 5 ≤ x) : (if cmpNum .lt 2 x = true then (1 : Int) else 0) ≠ 0 := by c_arith

/-- `c_ret` from a nested block (`bindFrom A ["x"] b`) of a loop whose
activation `A` is the function's by `SameFn`. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (u : Nat) (d : FunctionDecl) (body : FunctionBody) (A : Act) (b : BlockId) (m₀ M : Mem) (S : List Scope)
    (hA : SameFn (Act.start u d body) A) (hF : Fr L m₀ (bindFrom A ["x"] b) S M)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k (bindFrom A ["x"] b) stk M) := by
  c_ret hk
  rfl

/-- Signed `/` and `%` by 2 and by -1 of an in-range operand (not
`INT_MIN` for -1). -/
example (x : Int) (h0 : -2147483648 ≤ x) (h1 : x < 2147483648) : ∃ z, intArith .div true 32 x 2 = some z :=
  ⟨_, by c_val⟩

example (x : Int) (h0 : -2147483648 ≤ x) (h1 : x < 2147483648) : ∃ z, intArith .rem true 32 x 2 = some z :=
  ⟨_, by c_val⟩

example (x : Int) (h0 : -2147483648 < x) (h1 : x < 2147483648) : ∃ z, intArith .div true 32 x (-1) = some z :=
  ⟨_, by c_val⟩

example (x : Int) (h0 : -2147483648 < x) (h1 : x < 2147483648) : ∃ z, intArith .rem true 32 x (-1) = some z :=
  ⟨_, by c_val⟩

/-- The target of the goal's link, with another link's hypothesis first. -/
example (L₁ L₂ : Linked) (_h₂ : L₂.target = .x86_64_linux) (h₁ : L₁.target = .x86_64_linux) :
    convInt L₁.target .uchar 300 = 44 := by c_val

/-- A block alignment `d` known only to be a multiple of 4. -/
example (m : Mem) (b : BlockId) (d : Nat) (hd : 4 ∣ d) (hal : ∀ blk, m.blocks b = some blk → d ∣ blk.align) :
    ∀ blk, m.blocks b = some blk → 4 ∣ blk.align := by c_side

/-- A block over an abstract activation, its layouts by a hypothesis
(`layOf` cannot compute them). -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A : Act) (m₀ M : Mem) (hF : Fr L m₀ A [] M) (hD : DeclsOK L A ["x"] [.int 4 true 4])
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | skip

/-- A universe-polymorphic `c_bound` lemma. -/
def rgPoly {α : Type u} (xs : List α) : Nat := xs.length % 2

@[c_bound] theorem rgPoly_lt {α : Type u} (xs : List α) : rgPoly xs < 2 := Nat.mod_lt _ (by decide)

example (xs : List Int) : rgPoly xs ≤ 1 := by c_arith

/-- A local's declaration and its non-volatility across `SameFn`. -/
example (A B : Act) (_h : SameFn A B) (x : String) (lv : LocalVar) (_hL : A.localVar x = some lv) :
    B.localVar x = some lv := by c_side

example (A B : Act) (_h : SameFn A B) (x : String) : B.localVar x = A.localVar x := by c_side

example (L : Linked) (A B : Act) (_h : SameFn A B) (x : String) (_hv : declVol ⟨L, A⟩ (.local x) = false) :
    declVol ⟨L, B⟩ (.local x) = false := by c_side

/-- A signed `<<` of a negative operand whose product fits (GCC). -/
example (x : Int) (h0 : -1073741824 ≤ x) (h1 : x < 0) : intArith .shl true 32 x 1 = some (x * 2) := by c_val

/-- `c_ret` from a nested block, the function given as `A₀.fn = d`. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A₀ A : Act) (b : BlockId) (m₀ M : Mem) (S : List Scope)
    (hA : SameFn A₀ A) (hfn : A₀.fn = d) (hF : Fr L m₀ (bindFrom A ["x"] b) S M)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k (bindFrom A ["x"] b) stk M) := by
  c_ret hk
  rfl

/-! Round 10 -/

/-- Signed `%` (C17's truncating remainder) given through the Euclidean
remainder of the dividend's magnitude, both signs of the dividend. -/
example (x : Int) (h0 : 0 ≤ x) (h1 : x < 100) : intArith .rem true 32 x 3 = some (x % 3) := by c_val

example (x : Int) (h0 : -100 ≤ x) (h1 : x ≤ 0) : intArith .rem true 32 x 3 = some (-((-x) % 3)) := by c_val

/-- A declaration's facts through block bindings, with and without
`SameFn`, and `SameFn` in either direction. -/
example (A : Act) (x : String) (lv : LocalVar) (_hL : A.localVar x = some lv) :
    (bindFrom A ["y"] 1).localVar x = some lv := by c_side

example (L : Linked) (A : Act) (x : String) (_hv : declVol ⟨L, A⟩ (.local x) = false) :
    declVol ⟨L, bindFrom A ["y"] 1⟩ (.local x) = false := by c_side

example (L : Linked) (A B : Act) (_h : SameFn A B) (x : String) (_hv : declVol ⟨L, A⟩ (.local x) = false) :
    declVol ⟨L, bindFrom (bindFrom B ["y"] 1) ["z"] 2⟩ (.local x) = false := by c_side

example (A B : Act) (_h : SameFn A B) (x : String) (lv : LocalVar) (_hL : B.localVar x = some lv) :
    A.localVar x = some lv := by c_side

example (L : Linked) (A B : Act) (_h : SameFn A B) (x : String) (_hv : declVol ⟨L, B⟩ (.local x) = false) :
    declVol ⟨L, A⟩ (.local x) = false := by c_side

example (L : Linked) (A B : Act) (bb : BlockId) (_h : SameFn A B) (_hres : L.resolve B.unit "g" = some bb) :
    L.resolve A.unit "g" = some bb := by c_side

/-- `int x`, naturally aligned. -/
abbrev rgLx : LocalVar := { name := "x", type := rgI, align := 4, loc := default }

/-- A block whose local's layout comes from `A₀`'s declaration
(a hypothesis), past an unrelated `SameFn C A` and with `SameFn` in
either direction. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A₀ A C : Act) (m₀ M : Mem) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M) (_hC : SameFn C A)
    (_h : SameFn A₀ A) (_hL : A₀.localVar "x" = some rgLx) (_hv : declVol ⟨L, A₀⟩ (.local "x") = false)
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | skip

example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A₀ A : Act) (m₀ M : Mem) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M)
    (_h : SameFn A A₀) (_hL : A₀.localVar "x" = some rgLx) (_hv : declVol ⟨L, A₀⟩ (.local "x") = false)
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | skip

/-- The local's declaration given for `A` itself. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A : Act) (m₀ M : Mem) (hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M)
    (_hL : A.localVar "x" = some rgLx) (_hv : declVol ⟨L, A⟩ (.local "x") = false)
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | skip

/-- `c_ret` with `SameFn A A₀` and the function given at `A₀` (`A₀.fn = d`);
and with symbolic bindings and `A.fn = d`. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A₀ A : Act) (b : BlockId) (m₀ M : Mem) (S : List Scope)
    (hA : SameFn A A₀) (hfn : A₀.fn = d) (hF : Fr L m₀ (bindFrom A ["x"] b) S M)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k (bindFrom A ["x"] b) stk M) := by
  c_ret hk
  rfl

example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A : Act) (xs : List String) (b : BlockId) (m₀ M : Mem) (S : List Scope)
    (hfn : A.fn = d) (hF : Fr L m₀ (bindFrom A xs b) S M)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k (bindFrom A xs b) stk M) := by
  c_ret hk
  rfl

/-! Round 11 -/

/-- The agreement and avoidance premises of `vcg_iteInc` with the slots'
lookups given as hypotheses (a symbolic frame). -/
example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {s t : Slot} {v : Int} {l : SrcPos}
    (hF : Fr L m₀ A S M) (hx : look S "x" = some s) (hy : look S "y" = some t) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 4 v) M e₀ := by c_side

example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {s t : Slot} {l : SrcPos}
    (hF : Fr L m₀ A S M) (hx : look S "x" = some s) (hy : look S "y" = some t) :
    LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) := by
  c_side

/-- Signed wrapping given in closed form: a narrowing conversion, a
store's wrap and GCC's `<<`. -/
example (L : Linked) (hT : L.target = .x86_64_linux) (z : Int) (h0 : 128 ≤ z) (h1 : z < 256) :
    convInt L.target .schar z = z - 256 := by c_val

example (z : Int) (h0 : 128 ≤ z) (h1 : z < 256) : wrapInt true 1 z = z - 256 := by c_val

example (x : Int) (h0 : 1073741824 ≤ x) (h1 : x < 2147483648) :
    intArith .shl true 32 x 1 = some (2 * x - 4294967296) := by c_val

/-- A block whose declaration `lv` is abstract, its type and alignment
given; and one with the declaration's equation reversed, at an
activation `SameFn` relates to the block's through a binding: `layOf`
gives the layout `int` (in the first, the `DeclsOK` goal is left and
closed by `hD`; the second must discharge it). -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A : Act) (m₀ M : Mem) (lv : LocalVar) (_hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M)
    (_hL : A.localVar "x" = some lv) (_ht : lv.type = rgI) (_ha : lv.align = 4)
    (_hv : declVol ⟨L, A⟩ (.local "x") = false) (hD : True → DeclsOK L A ["x"] [.int 4 true 4])
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | exact hD trivial

example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A₀ A : Act) (m₀ M : Mem) (_hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M)
    (_h : SameFn A₀ (bindFrom A ["y"] 1)) (_hL : some rgLx = A₀.localVar "x")
    (_hv : declVol ⟨L, A₀⟩ (.local "x") = false)
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  exact h _

example (A : Act) (xs : List String) (b : BlockId) (x : String) (lv : LocalVar) (_hL : some lv = A.localVar x) :
    (bindFrom A xs b).localVar x = some lv := by c_side

/-- `c_ret` with the function given at another binding of `A`. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A : Act) (xs ys : List String) (b c : BlockId) (m₀ M : Mem) (S : List Scope)
    (hfn : (bindFrom A ys c).fn = d) (hF : Fr L m₀ (bindFrom A xs b) S M)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k (bindFrom A xs b) stk M) := by
  c_ret hk
  rfl

/-! Round 12 -/

/-- `SameFn` with block bindings at both ends: a declaration, its
volatility, the unit, and a reversed fact of each. -/
example (A B : Act) (xs ys : List String) (b c : BlockId) (_h : SameFn (bindFrom A xs b) (bindFrom B ys c))
    (x : String) (lv : LocalVar) (_hL : A.localVar x = some lv) : B.localVar x = some lv := by c_side

example (L : Linked) (A B : Act) (xs ys : List String) (b c : BlockId)
    (_h : SameFn (bindFrom A xs b) (bindFrom B ys c)) (x : String)
    (_hv : declVol ⟨L, A⟩ (.local x) = false) : declVol ⟨L, B⟩ (.local x) = false := by c_side

example (L : Linked) (A B : Act) (xs ys : List String) (b c : BlockId) (bb : BlockId)
    (_h : SameFn (bindFrom A xs b) (bindFrom B ys c)) (_hres : L.resolve A.unit "g" = some bb) :
    L.resolve B.unit "g" = some bb := by c_side

example (A B : Act) (_h : SameFn A B) (x : String) (lv : LocalVar) (_hL : some lv = A.localVar x) :
    B.localVar x = some lv := by c_side

example (L : Linked) (A B : Act) (_h : SameFn A B) (x : String) (_hv : false = declVol ⟨L, A⟩ (.local x)) :
    declVol ⟨L, B⟩ (.local x) = false := by c_side

example (L : Linked) (A B : Act) (bb : BlockId) (_h : SameFn A B) (_hres : some bb = L.resolve A.unit "g") :
    L.resolve B.unit "g" = some bb := by c_side

/-- `c_ret` with `SameFn` bound at both ends, and with the function
given at a bound source activation. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A B : Act) (xs ys : List String) (b c : BlockId) (m₀ M : Mem) (S : List Scope)
    (hA : SameFn (bindFrom A xs b) (bindFrom B ys c)) (hfn : A.fn = d) (hF : Fr L m₀ B S M)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k B stk M) := by
  c_ret hk
  rfl

example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A B : Act) (xs : List String) (b : BlockId) (m₀ M : Mem) (S : List Scope)
    (hA : SameFn A B) (hfn : (bindFrom A xs b).fn = d) (hF : Fr L m₀ B S M)
    (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k B stk M) := by
  c_ret hk
  rfl

/-- A declaration's type given reversed. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A : Act) (m₀ M : Mem) (lv : LocalVar) (hF : Fr L m₀ A [] M)
    (_hL : A.localVar "x" = some lv) (_ht : rgI = lv.type) (hD : True → DeclsOK L A ["x"] [.int 4 true 4])
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | exact hD trivial

/-- A given value past a later value hypothesis that does not fit it. -/
example (X : Ctx) (m : Mem) (e : Ast.Expr) (x y : Int) (_hx : pureVal X m e = some x)
    (_hy : pureVal X m e = some y) : pureVal X m e = some (x + 0) := by c_val

/-! Round 13 -/

/-- `vcg_iteInc`'s premises with the names' distinctness given as
`y ≠ x`. -/
example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {s t : Slot} {v : Int} {l : SrcPos} {x y : String}
    (hF : Fr L m₀ A S M) (hx : look S x = some s) (hy : look S y = some t) (hn : y ≠ x) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local y)) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 4 v) M e₀ := by c_side

example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {s t : Slot} {l : SrcPos} {x y : String}
    (hF : Fr L m₀ A S M) (hx : look S x = some s) (hy : look S y = some t) (hn : y ≠ x) :
    LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local y)) rgI .lvalue l) false false []) rgI .rvalue l) := by
  c_side

/-- Hypotheses reversed: the target, a read's lookup, layout and value,
a value hypothesis, and `c_ret`'s scopes and function. -/
example (L : Linked) (hT : .x86_64_linux = L.target) : convInt L.target .uchar 300 = 44 := by c_val

example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {s : Slot} {z : Int} {l : SrcPos}
    (hF : Fr L m₀ A S M) (hl : some s = look S "x") (hlay : .int 4 true 4 = s.lay) (hv : .int z = s.v)
    (hlo : LayOK L A rgI (.int 4 true 4)) :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "x")) rgI .lvalue l) false false []) rgI .rvalue l) =
      some z := by c_val

example (X : Ctx) (m : Mem) (e : Ast.Expr) (z : Int) (_h : some z = pureVal X m e) : pureVal X m e = some z := by
  c_val

example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d : FunctionDecl) (A B : Act) (m₀ M : Mem) (S : List Scope)
    (hA : SameFn A B) (hfn : d = A.fn) (hF : Fr L m₀ B S M) (hsc : scopes S = k.scopes)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k B stk M) := by
  c_ret hk
  rfl

/-! Round 14 -/

/-- `≥` and `>` hypotheses, alone and inside `∧` (through `c_val`: `Sweep`). -/
example (n : Nat) (h : n ≥ 4) : n + 1 ≥ 5 := by c_side
example (n : Nat) (h : n > 4) : n + 1 > 5 := by c_side
example (n : Nat) (h : n > 4 ∧ n ≥ 3) : n + 1 > 5 := by c_side

/-- Block-number equalities kept for the arithmetic. -/
example (a b : BlockId) (he : a = b) : (a : Nat) + 1 ≤ (b : Nat) + 1 := by c_side
example (a b : BlockId) (he : a = b ∨ a = 0) (hb : b ≤ 10) : (a : Nat) + 1 ≤ 11 := by c_side

/-- `vcg_iteInc`'s agreement and avoidance premises with the slots'
lookups giving constructors. -/
example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {bx by' : BlockId} {z w v : Int} {l : SrcPos}
    (hF : Fr L m₀ A S M) (hx : look S "x" = some ⟨"x", bx, .int 4 true 4, .int z⟩)
    (hy : look S "y" = some ⟨"y", by', .int 4 true 4, .int w⟩) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M bx 4 v) M e₀ := by c_side
example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {bx by' : BlockId} {z w : Int} {l : SrcPos}
    (hF : Fr L m₀ A S M) (hx : look S "x" = some ⟨"x", bx, .int 4 true 4, .int z⟩)
    (hy : look S "y" = some ⟨"y", by', .int 4 true 4, .int w⟩) :
    LoadsAvoid ⟨L, A⟩ M bx (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) := by
  c_side

-- An unproved linear goal reports the arithmetic failure.
/-- error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  a ≥ 0
where
 a := ↑n
-/
#guard_msgs (error, drop info) in
example (n : Nat) : n + 1 ≤ n := by c_arith

/-! Round 15 -/

/-- The function and body of a bound activation from a fact at another
binding of it. -/
example (A : Act) (xs ys : List String) (b c : BlockId) (d : FunctionDecl) (h : (bindFrom A xs b).fn = d) :
    (bindFrom A ys c).fn = d := by c_side
example (A : Act) (xs ys : List String) (b c : BlockId) (fb : FunctionBody) (h : (bindFrom A xs b).body = fb) :
    (bindFrom A ys c).body = fb := by c_side

/-- A reversed `≠` about a bound activation's unit. -/
example (L : Linked) (A : Act) (xs ys : List String) (b c n : Nat)
    (h : some n ≠ L.resolve (bindFrom A xs b).unit "g") : L.resolve (bindFrom A ys c).unit "g" ≠ some n := by
  c_side

/-- A unit goal the `SameFn` rewrite closes. -/
example (A B : Act) (h : SameFn A B) : B.unit = A.unit := by c_side
example (A B : Act) (xs : List String) (b : BlockId) (h : SameFn A B) : (bindFrom B xs b).unit = A.unit := by c_side

/-- A concrete unit across `SameFn`, with no target hypothesis. -/
example (A : Act) (d : FunctionDecl) (fb : FunctionBody) (h : SameFn (Act.start 0 d fb) A) : A.unit = 0 := by c_side
example (A : Act) (d : FunctionDecl) (fb : FunctionBody) (h : SameFn (Act.start 0 d fb) A) : A.unit < 1 := by c_side

/-- A reversed `≠` across `SameFn`. -/
example (L : Linked) (A B : Act) (n : Nat) (h : SameFn A B) (hn : some n ≠ L.resolve A.unit "g") :
    L.resolve B.unit "g" ≠ some n := by c_side

/-- `c_ret` with the function given at another `Act.start`. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (d d' : FunctionDecl) (fb : FunctionBody) (m₀ M : Mem) (S : List Scope)
    (hfn : (Act.start 0 d fb).fn = d') (hF : Fr L m₀ (Act.start 1 d fb) S M) (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = d' → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int 3) k a' stk m₂)) :
    Exec L E log Q (.ret (.int 3) k (Act.start 1 d fb) stk M) := by
  c_ret hk
  rfl

/-- An `↔` hypothesis kept by `c_arith`. -/
example (n m : Nat) (h : n < 4 ↔ m = 0) (hm : m = 0) : n ≤ 3 := by c_arith

/-- Two links' targets, both needed. -/
example (L₁ L₂ : Linked) (h₂ : L₂.target = .x86_64_linux) (h₁ : L₁.target = .x86_64_linux) :
    convInt L₁.target .uchar 300 + convInt L₂.target .uchar 300 = 88 := by c_side

/-! Round 16 -/

/-- A link's target through an equation with another link's, both
orientations and both hypothesis orders, in `c_side`, `c_arith` and
`c_val`. -/
example (K L : Linked) (h : K.target = L.target) (hk : K.target = .x86_64_linux) :
    L.target.intWidth .int = 32 := by c_side
example (K L : Linked) (hk : K.target = .x86_64_linux) (h : K.target = L.target) :
    L.target.intWidth .int = 32 := by c_side
example (K L : Linked) (h : L.target = K.target) (hk : K.target = .x86_64_linux) :
    L.target.intWidth .int = 32 := by c_side
example (K L : Linked) (hk : .x86_64_linux = K.target) (h : L.target = K.target) :
    L.target.intWidth .int = 32 := by c_side
example (K L : Linked) (h : K.target = L.target) (hk : K.target = .x86_64_linux) (n : Nat) (hn : n < 4) :
    n < L.target.intWidth .int := by c_arith
example (K L : Linked) (h : K.target = L.target) (hk : K.target = .x86_64_linux) :
    convInt L.target .uchar 300 = 44 := by c_val
example (K L : Linked) (hk : L.target = .x86_64_linux) (h : K.target = L.target) :
    convInt K.target .uchar 300 = 44 := by c_val

/-! Round 17 -/

/-- A closed target through a link equation, against an open one. -/
example (K L : Linked) (T : Target) (h : K.target = L.target) (_hk : K.target = T)
    (hl : L.target = .x86_64_linux) : K.target.intWidth .uint = 32 := by c_side
example (K L : Linked) (T : Target) (h : K.target = L.target) (_hk : K.target = T)
    (hl : L.target = .x86_64_linux) : convInt K.target .uchar 300 = 44 := by c_val
example (K L : Linked) (T : Target) (h : K.target = L.target) (_hk : K.target = T)
    (hl : L.target = .x86_64_linux) (n : Nat) (hn : n < 32) : n < K.target.intWidth .uint := by c_arith

/-- `c_mod_facts` on block numbers. -/
example (a b : BlockId) : a % b ≤ a := by c_arith
example (a b : BlockId) : a / b ≤ a := by c_arith
example (a b : BlockId) : a >>> b ≤ a := by c_arith
example (a b : BlockId) : a &&& b ≤ a := by c_arith
example (a b : BlockId) : a &&& b ≤ b := by c_arith

/-! Round 18 -/

/-- Two open targets for one link, directly and through a link equation,
in `c_side`, `c_arith` and `c_val` (both orientations). -/
example (L : Linked) (T U : Target) (hT : L.target = T) (hU : L.target = U) :
    L.target.intWidth .int = U.intWidth .int := by c_side
example (K L : Linked) (T U : Target) (hT : L.target = T) (h : K.target = L.target) (hU : K.target = U) :
    L.target.intWidth .int = U.intWidth .int := by c_side
example (L : Linked) (T U : Target) (hT : L.target = T) (hU : L.target = U) (n : Nat)
    (hn : n < U.intWidth .int) : n < L.target.intWidth .int := by c_arith
example (L : Linked) (T U : Target) (hT : L.target = T) (hU : L.target = U) :
    convInt L.target .uchar 300 = convInt U .uchar 300 := by c_val
example (L : Linked) (T U : Target) (hT : L.target = T) (hU : U = L.target) :
    convInt L.target .uchar 300 = convInt U .uchar 300 := by c_val

/-- `layOf` with the outer `QualType.mk` visible and its `CType` open, the
type given by a hypothesis; then with `.int` visible and its kind open. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A : Act) (m₀ M : Mem) (ct : CType) (_hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M)
    (_hL : A.localVar "x" = some { name := "x", type := .mk ct {} none, align := 4, loc := default })
    (_ht : (({ name := "x", type := .mk ct {} none, align := 4, loc := default } : LocalVar)).type = rgI)
    (hD : True → DeclsOK L A ["x"] [.int 4 true 4])
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | exact hD trivial | skip

/-! Round 19 -/

example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A : Act) (m₀ M : Mem) (ik : IntKind) (_hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M)
    (_hL : A.localVar "x" = some { name := "x", type := .mk (.int ik) {} none, align := 4, loc := default })
    (_ht : (({ name := "x", type := .mk (.int ik) {} none, align := 4, loc := default } : LocalVar)).type = rgI)
    (hD : True → DeclsOK L A ["x"] [.int 4 true 4])
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | exact hD trivial | skip

/-! Round 20 -/

/-- `vcg_iteInc`'s premises over a frame written out, the stored block
already reduced, with no lookup hypotheses. -/
example {L : Linked} {A : Act} {m₀ M : Mem} {bx by' c : BlockId} {v : Int} {l : SrcPos}
    (hF : Fr L m₀ A [⟨c, 2, [⟨"x", bx, .int 4 true 4, .int 5⟩, ⟨"y", by', .int 4 true 4, .int 6⟩]⟩] M) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M bx 4 v) M e₀ := by c_side
example {L : Linked} {A : Act} {m₀ M : Mem} {bx by' c : BlockId} {l : SrcPos}
    (hF : Fr L m₀ A [⟨c, 2, [⟨"x", bx, .int 4 true 4, .int 5⟩, ⟨"y", by', .int 4 true 4, .int 6⟩]⟩] M) :
    LoadsAvoid ⟨L, A⟩ M bx (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) := by
  c_side

/-- The same premises over the heap mode's frame (`FrB true`, the `FrB`
branch of `c_frame_looks`): a frame written out with no lookups, and a
symbolic frame with the lookups given. -/
example {L : Linked} {A : Act} {m₀ M : Mem} {bx by' c : BlockId} {v : Int} {l : SrcPos}
    (hF : FrB true L m₀ A [⟨c, 2, [⟨"x", bx, .int 4 true 4, .int 5⟩, ⟨"y", by', .int 4 true 4, .int 6⟩]⟩] M) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M bx 4 v) M e₀ := by c_side
example {L : Linked} {A : Act} {m₀ M : Mem} {bx by' c : BlockId} {l : SrcPos}
    (hF : FrB true L m₀ A [⟨c, 2, [⟨"x", bx, .int 4 true 4, .int 5⟩, ⟨"y", by', .int 4 true 4, .int 6⟩]⟩] M) :
    LoadsAvoid ⟨L, A⟩ M bx (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) := by
  c_side
example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {s t : Slot} {v : Int} {l : SrcPos}
    (hF : FrB true L m₀ A S M) (hx : look S "x" = some s) (hy : look S "y" = some t) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 4 v) M e₀ := by c_side
example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {s t : Slot} {l : SrcPos}
    (hF : FrB true L m₀ A S M) (hx : look S "x" = some s) (hy : look S "y" = some t) :
    LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) := by
  c_side

/-- The agreement premise after a `have` (the goal annotated). -/
example {L : Linked} {A : Act} {S : List Scope} {m₀ M : Mem} {bx by' : BlockId} {z w v : Int} {l : SrcPos}
    (hF : Fr L m₀ A S M) (hx : look S "x" = some ⟨"x", bx, .int 4 true 4, .int z⟩)
    (hy : look S "y" = some ⟨"y", by', .int 4 true 4, .int w⟩) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M bx 4 v) M e₀ := by
  have _hh : True := trivial
  c_side

/-- `c_spine` after a `have` (the goal annotated): no panic (a panic is
printed to the build's output, not a message). -/
example (L : Linked) (A : Act) (p : Param) (ps : List Param) (q : Ptr) (vs : List Val) (ls : List Lay)
    (hp : PtrParam L.target p) (hv : declVol ⟨L, A⟩ (.local p.var.name) = false) (h : ParamsOK L A ps vs ls) :
    ParamsOK L A (p :: ps) (.ptr q :: vs) (.ptr :: ls) := by
  have _hh : True := trivial
  c_side

/-! Round 21 -/

/-- A link's target whose link mentions another link's target. -/
example (K : Target → Linked) (L : Linked) (hL : L.target = .x86_64_linux)
    (hK : (K L.target).target = .x86_64_linux) : (K L.target).target.intWidth .int = 32 := by c_side
example (K : Target → Linked) (L : Linked) (hL : L.target = .x86_64_linux)
    (hK : (K L.target).target = .x86_64_linux) (n : Nat) (hn : n < 32) :
    n < (K L.target).target.intWidth .int := by c_arith
example (K : Target → Linked) (L : Linked) (hL : L.target = .x86_64_linux)
    (hK : (K L.target).target = .x86_64_linux) : convInt (K L.target).target .uchar 300 = 44 := by c_val

/-- A written-out frame whose slot names are not string literals. -/
example {L : Linked} {A : Act} {m₀ M : Mem} {bx by' c : BlockId} {v : Int} {l : SrcPos}
    (hF : Fr L m₀ A [⟨c, 2, [⟨String.singleton 'x', bx, .int 4 true 4, .int 5⟩,
      ⟨String.singleton 'y', by', .int 4 true 4, .int 6⟩]⟩] M) :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) →
      ValsAgree ⟨L, A⟩ (storeMem M bx 4 v) M e₀ := by c_side
example {L : Linked} {A : Act} {m₀ M : Mem} {bx by' c : BlockId} {l : SrcPos}
    (hF : Fr L m₀ A [⟨c, 2, [⟨String.singleton 'x', bx, .int 4 true 4, .int 5⟩,
      ⟨String.singleton 'y', by', .int 4 true 4, .int 6⟩]⟩] M) :
    LoadsAvoid ⟨L, A⟩ M bx (.mk (.conv .lvalue (.mk (.var (.local "y")) rgI .lvalue l) false false []) rgI .rvalue l) := by
  c_side

/-- A global's volatility between two bindings of an activation. -/
example (L : Linked) (A : Act) (xs ys : List String) (b c : BlockId)
    (h : declVol ⟨L, bindFrom A xs b⟩ (.global "g" none) = false) :
    declVol ⟨L, bindFrom A ys c⟩ (.global "g" none) = false := by c_side
example (L : Linked) (A : Act) (xs ys : List String) (b c : BlockId)
    (h : false = declVol ⟨L, bindFrom A xs b⟩ (.global "g" none)) :
    declVol ⟨L, bindFrom A ys c⟩ (.global "g" none) = false := by c_side

/-! Round 22 -/

/-- A local's name through the target, across `SameFn` (declaration and
volatility). -/
abbrev rgB22 (d : FunctionDecl) : Act := Act.start 0 d { params := #[], locals := #[rgLx], body := .null }

example (L : Linked) (A : Act) (d : FunctionDecl) (h : SameFn (rgB22 d) A) (hT : L.target = .x86_64_linux) :
    A.localVar (if L.target.intWidth .int = 32 then "x" else "y") = some rgLx := by c_side
example (L : Linked) (A : Act) (d : FunctionDecl) (h : SameFn (rgB22 d) A) (hT : L.target = .x86_64_linux) :
    declVol ⟨L, A⟩ (.local (if L.target.intWidth .int = 32 then "x" else "y")) = false := by c_side

/-- `layOf` through a `SameFn` chain past an activation whose declaration
of `x` has no known type. -/
example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {stk : List Frame}
    (A B C : Act) (m₀ M : Mem) (lv : LocalVar) (_hT : L.target = .x86_64_linux) (hF : Fr L m₀ A [] M)
    (_h₁ : SameFn A B) (_h₂ : SameFn B C) (_hB : B.localVar "x" = some lv) (_hC : C.localVar "x" = some rgLx)
    (hD : True → DeclsOK L A ["x"] [.int 4 true 4])
    (h : ∀ M', Exec L E log Q (.stmt .null (.seq [] (.endBlock (List.range' M.next 1) k))
      (bindFrom A ["x"] M.next) stk M')) :
    Exec L E log Q (.stmt (.block #["x"] #[]) k A stk M) := by
  c_step
  all_goals first | exact h _ | exact hD trivial | skip

/-- An unsigned `<<` that wraps, the count symbolic (`ia_shl_uw`). -/
example (y : Int) (h0 : 1 ≤ y) (h1 : y < 32) :
    intArith .shl false 32 2147483648 y = some ((2147483648 * 2 ^ y.toNat) % 2 ^ 32) := by c_val

-- `c_body` with a root-qualified name.
c_body _root_.rgRootProbe := (LeanCFrontend.Ast.Stmt.null : LeanCFrontend.Ast.Stmt)
example : ∃ p, (LeanCFrontend.Ast.Stmt.null : LeanCFrontend.Ast.Stmt) = _root_.rgRootProbe.body p := _root_.rgRootProbe.eq

end VerifiedCC.Logic.VCG.Examples
