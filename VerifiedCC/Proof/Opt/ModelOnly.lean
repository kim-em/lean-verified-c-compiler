/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Lts

/-!
# The model-only classification

docs/design/OPT.md, sections 2.1 and 3.3. `Opt.Refines MO` lets a pass
use the source's undefined behaviour as an escape only through a step
from a state that `MO` does not mark (`Proof/Opt/Refines.lean`). The
contract's marking, `ModelOnly gs`, is the complement of an **exact,
positive list of genuine failures** (`Genuine`): every failing
transition of `Cfg.lts` not in the list counts as model-only. Passes may
assume the absence of undefined behaviour only through this list. The
list errs on the side of caution: a failure the model has where the
admitted source profile defines the behaviour must never be in it, and
a failure left out only makes the contract harder to meet.

**The list.** A `.run` state is `Genuine` when its next instruction or
terminator evaluates an operand (`instrOps`, `termOps`; for a branch,
its condition and then the taken edge's arguments) that fails at an
integer operator's undefined case (`ExprUB`), on operands that are
determinate integers within their type's range:

* signed `+`, `-`, `*` and unary `-` that overflow, and signed `/` of
  the most negative value by -1 (C17 6.5p5);
* `/` and `%` by zero, signed or unsigned (C17 6.5.5p5);
* a shift whose count is negative, or at least the width of the left
  operand's (promoted) type (C17 6.5.7p3).

These are the same in C99, C11 and C17, so they are judged without the
unit's edition, which `Cfg.Unit` does not carry. The operator's
undefined case is the C semantics' (`C.intArith`, `C.intUnary`), which
`Expr.eval` applies unchanged. An operator nested inside an operand
counts too: every subexpression of a `Cfg` expression is evaluated (it
has no short-circuit form), as C evaluates every operand of these
operators.

**Left out, so model-only**, each deliberately:

* signed `%` of the most negative value by -1: undefined in C11 and C17
  (6.5.5p6), but C99's 6.5.5p6 has no such clause, and the edition is
  not known here;
* a floating-to-integer conversion out of range (`ftoi`): undefined by
  6.3.1.4p1, but unspecified under Annex F (F.4), which the target
  provides;
* every failure on an indeterminate operand (`undef`, `mixed`), whatever
  the operator: `c17-147`, the C99-only `c17-127` and the lost
  fragments of `c17-143`, `c17-144` and `c17-146` (docs/C-SEMANTICS.md)
  are model-only failures of this kind. `c17-127` therefore needs no
  exit from the premise: it is never in the list, and when the widening
  defines the C99 uses or excludes them, the list is unchanged;
* passing or returning an indeterminate value or a dangling pointer
  (`Step.callUB`, `retIndetUB`, `retOutUB`: restriction 2 of
  docs/C-SEMANTICS.md, *Restrictions of the supported domain*, less
  defined than C17);
* every memory access, pointer operation and call that fails for a
  reason other than an operand above, and slots or parameters that cannot be placed
  (`allocUB`, `callInUB`; restriction 1).

**Widening the list** is a change of this module. Each new entry needs
its own C17 citation (with C99's, as the edition is not known) and a
test that the case is undefined there, beside those of
`ModelOnlyTests.lean`. A semantics fix that changes a listed transition
(an operator's undefined cases) re-proves the passes that depend on it;
#267's indeterminate-read fix changes no listed transition, since an
indeterminate operand is never genuine, but it does re-prove the passes
that depend on loads' results.

`genuine_step` checks that the list is exact: from a `Genuine` state,
every step of `Cfg.lts` enters undefined behaviour.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-! ## Genuine failures of expressions -/

/-- **An integer operator's undefined case**, at or inside an expression:
the operator of a node whose operands evaluate to integers within their
types' ranges has no result, and the case is one C99, C11 and C17 all
leave undefined (module docstring); or some operand already has one. -/
inductive ExprUB (X : Ctx) (ρ : Temps) : {t : Sty} → Expr t → Prop
  /-- Signed overflow, signed `INT_MIN / -1`, and `/` or `%` by zero
  (6.5p5, 6.5.5p5): not the signed `%` of `INT_MIN` by -1. -/
  | bin {w : Bits} {s : Bool} {op : IntBin} {a b : Expr (.int w s)} {x y : Int} :
      a.eval X ρ = some (.int x) → b.eval X ρ = some (.int y) →
      Sty.IntFits w s x → Sty.IntFits w s y →
      C.intArith op.op s w.n x y = none → (op = .rem → y = 0) → ExprUB X ρ (.bin op a b)
  /-- A shift count out of range (6.5.7p3). -/
  | shift {w w' : Bits} {s s' : Bool} {op : Shift} {a : Expr (.int w s)} {n : Expr (.int w' s')} {x y : Int} :
      a.eval X ρ = some (.int x) → n.eval X ρ = some (.int y) →
      Sty.IntFits w s x → Sty.IntFits w' s' y →
      C.intArith op.op s w.n x y = none → ExprUB X ρ (.shift op a n)
  /-- Signed negation of the most negative value (6.5p5). -/
  | neg {w : Bits} {s : Bool} {a : Expr (.int w s)} {x : Int} :
      a.eval X ρ = some (.int x) → Sty.IntFits w s x →
      C.intUnary .neg s w.n x = none → ExprUB X ρ (.un .neg a)
  -- An operand's genuine failure.
  | binL {w : Bits} {s : Bool} {op : IntBin} {a b : Expr (.int w s)} : ExprUB X ρ a → ExprUB X ρ (.bin op a b)
  | binR {w : Bits} {s : Bool} {op : IntBin} {a b : Expr (.int w s)} : ExprUB X ρ b → ExprUB X ρ (.bin op a b)
  | shiftL {w w' : Bits} {s s' : Bool} {op : Shift} {a : Expr (.int w s)} {n : Expr (.int w' s')} :
      ExprUB X ρ a → ExprUB X ρ (.shift op a n)
  | shiftR {w w' : Bits} {s s' : Bool} {op : Shift} {a : Expr (.int w s)} {n : Expr (.int w' s')} :
      ExprUB X ρ n → ExprUB X ρ (.shift op a n)
  | un {w : Bits} {s : Bool} {op : IntUn} {a : Expr (.int w s)} : ExprUB X ρ a → ExprUB X ρ (.un op a)
  | cmpL {w : Bits} {s : Bool} {op : Cmp} {a b : Expr (.int w s)} : ExprUB X ρ a → ExprUB X ρ (.cmp op a b)
  | cmpR {w : Bits} {s : Bool} {op : Cmp} {a b : Expr (.int w s)} : ExprUB X ρ b → ExprUB X ρ (.cmp op a b)
  | lnot {w : Bits} {s : Bool} {a : Expr (.int w s)} : ExprUB X ρ a → ExprUB X ρ (.lnot a)
  | conv {w w' : Bits} {s s' : Bool} {a : Expr (.int w s)} : ExprUB X ρ a → ExprUB X ρ (.conv (w' := w') (s' := s') a)
  | fneg {f : C.FFmt} {a : Expr (.flt f)} : ExprUB X ρ a → ExprUB X ρ (.fneg a)
  | fcmpL {f : C.FFmt} {op : Cmp} {a b : Expr (.flt f)} : ExprUB X ρ a → ExprUB X ρ (.fcmp op a b)
  | fcmpR {f : C.FFmt} {op : Cmp} {a b : Expr (.flt f)} : ExprUB X ρ b → ExprUB X ρ (.fcmp op a b)
  | ftruth {f : C.FFmt} {a : Expr (.flt f)} : ExprUB X ρ a → ExprUB X ρ (.ftruth a)
  | itof {w : Bits} {s : Bool} {f : C.FFmt} {a : Expr (.int w s)} : ExprUB X ρ a → ExprUB X ρ (.itof (f := f) a)
  | ftoi {f : C.FFmt} {w : Bits} {s : Bool} {a : Expr (.flt f)} : ExprUB X ρ a → ExprUB X ρ (.ftoi (w := w) (s := s) a)

/-- An expression with a genuine failure does not evaluate. -/
theorem ExprUB.eval_none {X : Ctx} {ρ : Temps} {t : Sty} {e : Expr t} (h : ExprUB X ρ e) : e.eval X ρ = none := by
  induction h with
  | bin ha hb _ _ hn _ => simp [Expr.eval, ha, hb, asInt, hn]
  | shift ha hb _ _ hn => simp [Expr.eval, ha, hb, asInt, hn]
  | neg ha _ hn => simp [Expr.eval, ha, asInt, IntUn.op, hn]
  | binL _ ih => simp [Expr.eval, ih, asInt]
  | binR _ ih => simp only [Expr.eval, ih, asInt]; split <;> simp_all
  | shiftL _ ih => simp [Expr.eval, ih, asInt]
  | shiftR _ ih => simp only [Expr.eval, ih, asInt]; split <;> simp_all
  | un _ ih => simp [Expr.eval, ih, asInt]
  | cmpL _ ih => simp [Expr.eval, ih, asInt]
  | cmpR _ ih => simp only [Expr.eval, ih, asInt]; split <;> simp_all
  | lnot _ ih => simp [Expr.eval, ih, asInt]
  | conv _ ih => simp [Expr.eval, ih, asInt]
  | fneg _ ih => simp [Expr.eval, ih]
  | fcmpL _ ih => simp [Expr.eval, ih]
  | fcmpR _ ih => simp only [Expr.eval, ih]; split <;> simp_all
  | ftruth _ ih => simp [Expr.eval, ih]
  | itof _ ih => simp [Expr.eval, ih, asInt]
  | ftoi _ ih => simp [Expr.eval, ih]

/-! ## The operands a step evaluates -/

/-- The operands an instruction evaluates: every one, for each of its
rules (`InstrStep`, `CallStep`). -/
def instrOps : Instr → List AExpr
  | .set _ e => [⟨_, e⟩]
  | .load _ p _ _ => [⟨_, p⟩]
  | .store p v _ => [⟨_, p⟩, ⟨_, v⟩]
  | .init p v _ => [⟨_, p⟩, ⟨_, v⟩]
  | .ptrAdd _ p k _ _ => [⟨_, p⟩, ⟨_, k⟩]
  | .ptrCmp _ _ p q => [⟨_, p⟩, ⟨_, q⟩]
  | .ptrDiff _ p q _ => [⟨_, p⟩, ⟨_, q⟩]
  | .ptrToInt _ p => [⟨_, p⟩]
  | .intToPtr _ e => [⟨_, e⟩]
  | .ptrTruth _ p => [⟨_, p⟩]
  | .copy d s _ => [⟨_, d⟩, ⟨_, s⟩]
  | .call _ (.direct _) _ args => args
  | .call _ (.indirect p) _ args => ⟨_, p⟩ :: args
  | .farith _ _ a b => [⟨_, a⟩, ⟨_, b⟩]
  | .fconv _ a => [⟨_, a⟩]

/-- **The genuine failures** (module docstring): a running state whose
next step evaluates an operand with a genuine failure (`ExprUB`), in
the activation's context. A branch evaluates its condition, then the
taken edge's arguments only. -/
def Genuine (gs : List Cfg.Unit) : State → Prop
  | .run (.op i :: _) _ a _ _ => ∃ e ∈ instrOps i, ExprUB (a.ctx gs) a.temps e.2
  | .run [] (.jump e) a _ _ => ∃ x ∈ e.args, ExprUB (a.ctx gs) a.temps x.2
  | .run [] (.branch c t f) a _ m => ExprUB (a.ctx gs) a.temps c ∨
      ∃ v b, c.eval (a.ctx gs) a.temps = some v ∧ C.truth m v = some b ∧
        ∃ x ∈ (if b then t else f).args, ExprUB (a.ctx gs) a.temps x.2
  | .run [] (.ret (some v)) a _ _ => ExprUB (a.ctx gs) a.temps v.2
  | _ => False

/-- **The model-only failures** of `Cfg.lts gs E`, as the states their
failing step is taken from: every state that is not `Genuine`. -/
def ModelOnly (gs : List Cfg.Unit) (s : State × List C.Event) : Prop := ¬ Genuine gs s.1

/-! ## The list is exact -/

theorem evalList_none {X : Ctx} {ρ : Temps} {es : List AExpr} (h : ∃ e ∈ es, ExprUB X ρ e.2) :
    evalList instrSem X ρ es = none := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    simp only [evalList, List.mapM_cons] at ih ⊢
    obtain ⟨x, hx, hu⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [instrSem, hu.eval_none]
    · cases instrSem.eval X ρ x.2 <;> simp [ih ⟨_, hx, hu⟩]

theorem instrStep_none {X : Ctx} {ρ : Temps} {i : Instr} {m ρ' m'}
    (h : ∃ e ∈ instrOps i, ExprUB X ρ e.2) : ¬ InstrStep X ρ i m ρ' m' := by
  obtain ⟨e, he, hu⟩ := h
  have hn := hu.eval_none
  intro hs
  cases hs <;> simp only [instrOps, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    first
    | (subst he; simp_all)
    | (rcases he with rfl | rfl <;> simp_all)

theorem retVal_genuine {gs : List Cfg.Unit} {r : Option AExpr} {a : Act} {stk : List Frame} {m : C.Mem}
    (hg : Genuine gs (.run [] (.ret r) a stk m)) : retVal instrSem gs a r = none := by
  cases r with
  | none => exact hg.elim
  | some e => exact ExprUB.eval_none (e := e.2) hg

/-- **The list is exact**: every step from a genuine failure enters
undefined behaviour. -/
theorem genuine_step {gs : List Cfg.Unit} {E : C.EnvSpec} {s s' : State × List C.Event} {l : Option C.Event}
    (hg : Genuine gs s.1) (hs : (Cfg.lts gs E).step s l s') : (Cfg.lts gs E).ub s' := by
  obtain ⟨s, log⟩ := s
  obtain ⟨s', log'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  simp only at hg hs
  cases hs with
  | op _ hx => exact absurd hx (instrStep_none hg)
  | opUB => trivial
  | call hc =>
    exfalso
    rename_i dst f sig args _ _ a _ _
    have hargs : evalList instrSem (a.ctx gs) a.temps args = none ∨
        calleeVal instrSem (a.ctx gs) a.temps f = none := by
      cases f with
      | direct g => exact .inl (evalList_none hg)
      | indirect p =>
        obtain ⟨e, he, hu⟩ := hg
        rcases List.mem_cons.mp he with rfl | he
        · exact .inr hu.eval_none
        · exact .inl (evalList_none ⟨e, he, hu⟩)
    cases hc <;> rcases hargs with h | h <;> simp_all
  | callUB => trivial
  | alloc => exact hg.elim
  | allocUB => trivial
  | free => exact hg.elim
  | jump ht => exact absurd ht.2 (by simp [evalList_none hg])
  | branch hc ht hk =>
    exfalso
    rcases hg with hu | ⟨v, b, hv, hb, hx⟩
    · rw [show instrSem.eval _ _ _ = _ from hu.eval_none] at hc; cases hc
    · rw [show instrSem.eval _ _ _ = _ from hv] at hc
      cases hc; rw [hb] at ht; cases ht
      obtain ⟨-, vs, hvs, -⟩ := hk
      rw [evalList_none hx] at hvs; cases hvs
  | branchUB => trivial
  | edgeUB => trivial
  | branchEdgeUB => trivial
  | retInternal hr => rw [retVal_genuine hg] at hr; cases hr
  | retIndetUB => trivial
  | retOut _ hr => rw [retVal_genuine hg] at hr; cases hr
  | retOutUB => trivial
  | retUB => trivial
  | trap => exact hg.elim
  | extRet => exact hg.elim
  | callIn => exact hg.elim
  | callInUB => exact hg.elim
  | exit => exact hg.elim
  | abort => exact hg.elim
  | envIdle => exact hg.elim
  | envStep => exact hg.elim
  | envBad => exact hg.elim

end VerifiedCC.Proof.Opt
