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
positive list of genuine failures** (`Genuine`): every step of
`Cfg.lts` into undefined behaviour from a state not in the list counts
as model-only (an environment violation is not undefined behaviour, so
never model-only and never against `NoModelOnly`). Passes may
assume the absence of undefined behaviour only through this list. The
list errs on the side of caution: a failure the model has where the
admitted source profile defines the behaviour must never be in it, and
a failure left out only makes the contract harder to meet.

**The list.** A `.run` state is `Genuine` when some operand among those
its next instruction evaluates (`instrOps`, a dynamic allocation's size
and each of its dimensions, an `alloca`'s size), or its terminator does (the
terminator arms of `Genuine`: a jump's arguments, a returned value, and
for a branch its condition, or the taken edge's arguments only, once the
condition has a truth value), is in one of the listed undefined cases of an integer operator
(`ExprUB`, `BinUB`), on operands that are determinate integers within
their type's range. The operands of an `.op` instruction count, and the
size and the dimensions of a dynamic allocation (`dynAlloc s (1 / 0) ds`,
`dynAlloc s 8 [1 / 0]`, `alloca (1 / 0)`, milestone 9); a dynamic
allocation whose operands are integers but whose dimensions do not
instantiate its template to a type of its size (`dynSnap`), or whose
block no placement holds, stays model-only. Each case is stated by its reason, not as "the
operator has no result", so a change to the C semantics' operators'
undefined cases does not change the reasons. Which states are genuine
still follows operand evaluation and reachability: a change that newly
defines an inner operand (GCC's signed left shift of a negative value,
say, in `1 / ((-1 << 1) + 2)`) can expose an outer listed case, and is
re-proved as a semantics fix that changes a listed transition (below):

* signed `+`, `-`, `*` and unary `-` that overflow, and signed `/` of
  the most negative value by -1 (C17 6.5p5);
* `/` and `%` by zero, signed or unsigned (C17 6.5.5p5);
* a shift whose count is negative, or at least the width of the left
  operand's (promoted) type (C17 6.5.7p3).

These are the same in C99, C11 and C17, so they are judged without the
unit's edition, which `Cfg.Unit` does not carry. Each listed case is
one the C semantics' operator refuses (`BinUB.intArith_none`,
`shift_none`, and the `neg` case of `ExprUB.eval_none`), which
`Expr.eval` applies unchanged. The C clauses are about the operator's
type after the usual promotions and conversions (6.3.1.1p2, 6.3.1.8p1;
for a shift, each operand's own promoted type and the left one's width,
6.5.7p3); a `Cfg` operator lowered from a C operator has that type,
since lowering (`Compile/Lower.lean`, `arithExpr`) builds it at the C
computation type, its operands converted first. Lowering also
synthesizes signed 64-bit operators of its own (the negated offset of
`p - i`, the counters of a zero-initialisation). The negation's listed
case needs an element count of `2 ^ 63`, so a byte displacement of at
least `2 ^ 63` (the stride is positive, and both pointers must be in one
array, 6.5.6p7–8), beyond every object's bound, so a
defined source execution never requires it (one that reaches it has
already made its C pointer subtraction undefined, 6.5.6p8). A counter
is incremented only while it is below its signed loop bound
(`zeroBody`), so never overflows. A hand-built `Cfg`
expression at a narrower type (a `.b8` shift of 1 by 8) is genuine by
this list though no C expression lowers to it: the list classifies
`Cfg` transitions, and that one is undefined in the IR as written.
An operator nested inside an operand
counts too: a `Cfg` expression has no short-circuit form, and evaluates
only if every operand does, as C evaluates every operand of these
operators (`Expr.eval` may stop at the first failing operand, and either
operand's listed case makes the node genuine).

**Left out, so model-only**, each deliberately:

* signed `%` of the most negative value by -1: undefined in C11 and C17
  (6.5.5p6), but C99's 6.5.5p6 has no such clause, and the edition is
  not known here;
* a floating-to-integer conversion out of range (`ftoi`): undefined in
  the shipped profile (6.3.1.4p1; docs/PROFILE.md, *Out-of-range
  float→integer conversion*), and left out only as a conservative
  choice of the list, which no pass needs yet; adding it is a widening
  (below);
* every failure an indeterminate operand (`undef`, `mixed`) causes,
  whatever the operator (an independent listed failure beside one,
  `x + (1 / 0)` with `x` indeterminate, stays genuine): `c17-147`, the C99-only `c17-127`,
  and `c17-146`'s indeterminate
  member read (docs/C-SEMANTICS.md)
  are model-only failures of this kind. A C99 unit that reaches
  `c17-127`'s failure (`unsigned char x; return x + 1;`, an unspecified
  value in C99) reaches a model-only failure, so it falsifies
  `NoModelOnly`, the premise of `Opt.run_refines`' `Opt.Refines`
  conjunct (each pass's `correct` and the schedule's unconditional
  `Sem.Refines` conjunct still hold of it), until the widening defines
  that transition or excludes those executions from the covered domain;
  the classification is unchanged either way;
* passing or returning an indeterminate value (`Step.callUB`,
  `retIndetUB`), and at the ABI boundary a dangling pointer
  (`retOutUB`, `callUB` through the conversion's `LivePtr`):
  restriction 2 of docs/C-SEMANTICS.md, *Restrictions of the supported
  domain*, less defined than C17 (`Cfg`'s internal return checks only
  that the value is not indeterminate);
* every memory access, pointer operation and call that fails for a
  reason other than an operand above, and slots or parameters that cannot be placed
  (`allocUB`, `callInUB`; restriction 1).

**Widening the list** is a change of this module (a new `BinUB` or
`ExprUB` case, or a new arm of `Genuine`). Each new entry needs
its own C17 citation (with C99's, as the edition is not known) and a
test that the case is undefined there, beside those of
`ModelOnlyTests.lean`. A semantics fix that changes a listed transition
(an operator's undefined cases) re-proves the passes that depend on it;
#267's indeterminate-read fix changes no listed transition, since an
indeterminate operand is never genuine, but it does re-prove the passes
that depend on loads' results.

`genuine_step` checks that the list is sound against `Cfg.lts`: from a
`Genuine` state, every step enters undefined behaviour.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-! ## Genuine failures of expressions -/

/-- **The listed undefined cases of a binary integer operator**, each
stated by its reason, on operands `x` and `y` of the operator's type
(signedness `s`, width `w`). This is the list itself: a case the C
semantics' operator (`C.intArith`) also refuses is not genuine unless
it is here (`BinUB.intArith_none` checks each entry is refused). -/
inductive BinUB : IntBin → Bool → Nat → Int → Int → Prop
  /-- Signed `+` whose exact result is out of range (6.5p5). -/
  | add {w x y} : ¬ C.FitsSigned w (x + y) → BinUB .add true w x y
  /-- Signed `-` whose exact result is out of range (6.5p5). -/
  | sub {w x y} : ¬ C.FitsSigned w (x - y) → BinUB .sub true w x y
  /-- Signed `*` whose exact result is out of range (6.5p5). -/
  | mul {w x y} : ¬ C.FitsSigned w (x * y) → BinUB .mul true w x y
  /-- Signed `/` whose quotient is out of range, `INT_MIN / -1` (6.5p5). -/
  | divOvf {w x y} : y ≠ 0 → ¬ C.FitsSigned w (x.tdiv y) → BinUB .div true w x y
  /-- `/` by zero, signed or unsigned (6.5.5p5). -/
  | divZero {s w x} : BinUB .div s w x 0
  /-- `%` by zero, signed or unsigned (6.5.5p5). -/
  | remZero {s w x} : BinUB .rem s w x 0

/-- Each listed case of a binary operator is one the C semantics
refuses. -/
theorem BinUB.intArith_none {op : IntBin} {s : Bool} {w : Nat} {x y : Int} (h : BinUB op s w x y) :
    C.intArith op.op s w x y = none := by
  cases h <;> simp_all [C.intArith, IntBin.op, C.checkS]

/-- A shift count out of range is one the C semantics refuses. -/
theorem shift_none {op : Shift} {s : Bool} {w : Nat} {x y : Int} (h : y < 0 ∨ (w : Int) ≤ y) :
    C.intArith op.op s w x y = none := by
  cases op <;> simp [C.intArith, Shift.op, h]

/-- **An integer operator's listed undefined case**, at or inside an
expression: the operator of a node whose operands evaluate to integers
within their types' ranges is in one of its listed cases (`BinUB`, a
shift count out of range, a signed negation out of range), each one C99,
C11 and C17 all leave undefined (module docstring); or some operand
already has one. -/
inductive ExprUB (X : Ctx) (ρ : Temps) : {t : Sty} → Expr t → Prop
  /-- A listed case of `+ - * / %` (`BinUB`). -/
  | bin {w : Bits} {s : Bool} {op : IntBin} {a b : Expr (.int w s)} {x y : Int} :
      a.eval X ρ = some (.int x) → b.eval X ρ = some (.int y) →
      Sty.IntFits w s x → Sty.IntFits w s y →
      BinUB op s w.n x y → ExprUB X ρ (.bin op a b)
  /-- A shift count that is negative or at least the width of the left
  operand's type (6.5.7p3). -/
  | shift {w w' : Bits} {s s' : Bool} {op : Shift} {a : Expr (.int w s)} {n : Expr (.int w' s')} {x y : Int} :
      a.eval X ρ = some (.int x) → n.eval X ρ = some (.int y) →
      Sty.IntFits w s x → Sty.IntFits w' s' y →
      (y < 0 ∨ (w.n : Int) ≤ y) → ExprUB X ρ (.shift op a n)
  /-- Signed negation whose result is out of range, `-INT_MIN` (6.5p5). -/
  | neg {w : Bits} {a : Expr (.int w true)} {x : Int} :
      a.eval X ρ = some (.int x) → Sty.IntFits w true x →
      ¬ C.FitsSigned w.n (-x) → ExprUB X ρ (.un .neg a)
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
  | bin ha hb _ _ hn => simp [Expr.eval, ha, hb, asInt, hn.intArith_none]
  | shift ha hb _ _ hn => simp [Expr.eval, ha, hb, asInt, shift_none hn]
  | neg ha _ hn => simp [Expr.eval, ha, asInt, IntUn.op, C.intUnary, C.checkS, hn]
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
  | .copy d s _ _ | .vaCopy d s => [⟨_, d⟩, ⟨_, s⟩]
  | .exposeFrags p _ => [⟨_, p⟩]
  | .call _ (.direct _) _ args => args
  | .call _ (.indirect p) _ args => ⟨_, p⟩ :: args
  | .farith _ _ a b => [⟨_, a⟩, ⟨_, b⟩]
  | .fconv _ a => [⟨_, a⟩]
  | .vload _ p _ _ => [⟨_, p⟩]
  | .vstore p v _ => [⟨_, p⟩, ⟨_, v⟩]
  | .ptrAddDyn _ p k _ st => [⟨_, p⟩, ⟨_, k⟩, ⟨_, st⟩]
  | .ptrDiffDyn _ p q st => [⟨_, p⟩, ⟨_, q⟩, ⟨_, st⟩]
  | .aload _ p _ _ _ => [⟨_, p⟩]
  | .astore p v _ _ | .armw _ _ p v _ _ _ => [⟨_, p⟩, ⟨_, v⟩]
  | .afence _ => []
  | .vaStart p | .vaEnd p | .vaArg _ p _ => [⟨_, p⟩]

/-- **The genuine failures** (module docstring): a running state with a
genuine failure (`ExprUB`), in the activation's context, in some operand
among those a successful next step needs, whatever else fails in the
step (`genuine_step`: every step from it enters undefined behaviour). A branch evaluates its condition, then the taken
edge's arguments only, once the condition has a truth value. -/
def Genuine (gs : List Cfg.Unit) : State → Prop
  | .run (.op i :: _) _ a _ _ => ∃ e ∈ instrOps i, ExprUB (a.ctx gs) a.temps e.2
  | .run (.dynAlloc _ n dims :: _) _ a _ _ =>
      ExprUB (a.ctx gs) a.temps n ∨ ∃ e ∈ dims, ExprUB (a.ctx gs) a.temps e
  | .run (.alloca _ n :: _) _ a _ _ => ExprUB (a.ctx gs) a.temps n
  | .run [] (.jump e) a _ _ => ∃ x ∈ e.args, ExprUB (a.ctx gs) a.temps x.2
  | .run [] (.branch c t f) a _ m => ExprUB (a.ctx gs) a.temps c ∨
      ∃ v b, c.eval (a.ctx gs) a.temps = some v ∧ C.truth m v = some b ∧
        ∃ x ∈ (if b then t else f).args, ExprUB (a.ctx gs) a.temps x.2
  | .run [] (.ret (some v) _) a _ _ => ExprUB (a.ctx gs) a.temps v.2
  | _ => False

/-- **The model-only failures** of `Cfg.lts gs E`, as the states their
failing step is taken from: every state that is not `Genuine`. -/
def ModelOnly (gs : List Cfg.Unit) (s : State × List C.Event) : Prop := ¬ Genuine gs s.1

/-! ## The list is sound -/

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
    | (rcases he with rfl | rfl | rfl <;> simp_all)

theorem volInstrStep_none {X : Ctx} {ρ : Temps} {i : Instr} {m ev ρ' m'}
    (h : ∃ e ∈ instrOps i, ExprUB X ρ e.2) : ¬ VolInstrStep X ρ i m ev ρ' m' := by
  obtain ⟨e, he, hu⟩ := h
  have hn := hu.eval_none
  intro hs
  cases hs <;> simp only [instrOps, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    first
    | (subst he; simp_all)
    | (rcases he with rfl | rfl <;> simp_all)

theorem atomVolInstrStep_none {X : Ctx} {ρ : Temps} {i : Instr} {m ev ρ' m'}
    (h : ∃ e ∈ instrOps i, ExprUB X ρ e.2) : ¬ AtomVolInstrStep X ρ i m ev ρ' m' := by
  obtain ⟨e, he, hu⟩ := h
  have hn := hu.eval_none
  intro hs
  cases hs <;> simp only [instrOps, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    first
    | (subst he; simp_all)
    | (rcases he with rfl | rfl <;> simp_all)

theorem retVal_genuine {gs : List Cfg.Unit} {r : Option AExpr} {first : List SlotId} {a : Act} {stk : List Frame}
    {m : C.Mem} (hg : Genuine gs (.run [] (.ret r first) a stk m)) : retVal instrSem gs a r = none := by
  cases r with
  | none => exact hg.elim
  | some e => exact ExprUB.eval_none (e := e.2) hg

/-- **The list is sound**: every step from a genuine failure enters
undefined behaviour. -/
theorem genuine_step {gs : List Cfg.Unit} {E : C.EnvSpec} {s s' : State × List C.Event} {l : Option C.Event}
    (hg : Genuine gs s.1) (hs : (Cfg.lts gs E).step s l s') : (Cfg.lts gs E).ub s' := by
  obtain ⟨s, log⟩ := s
  obtain ⟨s', log'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  simp only at hg hs
  cases hs with
  | op _ _ hx => exact absurd hx (instrStep_none hg)
  | opUB => trivial
  | vaArgPlacedUB => trivial
  | exposeRefused hf =>
    exfalso
    obtain ⟨e, he, hu⟩ := hg
    simp only [instrOps, List.mem_singleton] at he
    subst he
    obtain ⟨_, _, _, _, _, hp, -⟩ := hf
    have h0 := hu.eval_none
    exact absurd (h0.symm.trans hp) (by simp)
  | vol _ _ hx => exact absurd hx (volInstrStep_none hg)
  | atomVol _ _ hx => exact absurd hx (atomVolInstrStep_none hg)
  | volUB => trivial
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
  | dynAlloc hn _ hd =>
    rcases hg with hu | ⟨e, he, hu⟩
    · rw [show instrSem.eval _ _ _ = _ from hu.eval_none] at hn; cases hn
    · rw [evalDims_none (ev := instrSem.eval _ _) he hu.eval_none] at hd; cases hd
  | dynAllocUB => trivial
  | alloca hn => rw [show instrSem.eval _ _ _ = _ from hg.eval_none] at hn; cases hn
  | allocaUB => trivial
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
  | retOutRefused _ hr => rw [retVal_genuine hg] at hr; cases hr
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
