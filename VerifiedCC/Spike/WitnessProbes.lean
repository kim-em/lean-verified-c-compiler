/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Examples
import VerifiedCC.Spike.Progress

/-!
# Spike semantics of the Cerberus witness probes

docs/design/CERBERUS-WITNESS.md compares the spike's verdict on each probe
in `tests/cerberus/` with Cerberus's. This file checks the spike side: for
every probe in the overlap (p01 to p19 except p18), a hand translation of
the C program into a spike `Stmt` (the C line beside each statement), and a
theorem `probe_pNN_<verdict>` about it under the spike semantics `lts`, for
every float model, whose statement is the verdict's predicate:

* `none` (`VerdictNone fm pNN v vs`): the expected results are reachable
  (`Behaves ... (.term [.retOut v])`, one for each permitted result), no
  execution reaches UB (`Safe`), and every terminating execution returns
  one of them (the list is exhaustive); both from `NoUB` with the trace
  condition `RetsIn`, which the proof of each `none` probe establishes at
  each of its `return`s;
* `some` (`VerdictSome fm pNN v`): some execution reaches UB, and another
  returns `v`;
* `every` (`VerdictEvery fm pNN`): some execution reaches UB, and every
  behaviour is UB (`MustUB`).

Each proof starts with `show` and the predicate unfolded, so the statement
is visibly the conjunction it abbreviates. `VerifiedCC/Spike/WitnessCheck.lean`
uses every theorem at its probe's recorded verdict, so that `lake build`
checks the verdicts the witness script reports.
Beside each translation, `pNN_source_sha256` is the SHA-256 of the C source
it was reviewed against; WitnessCheck.lean restates it (checked by `rfl`)
and the witness script refuses a probe whose file has another hash, so a
probe's source cannot change without its translation being re-reviewed.

| probe | theorem |
|---|---|
| p01_roundtrip_exposed | `probe_p01_none` (returns 2) |
| p02_fabricated_int | `probe_p02_every` |
| p03_onepast_amb_deref | `probe_p03_none` (11 adjacent, 0 otherwise) |
| p04_onepast_amb_conflict | `probe_p04_some` (UB adjacent, 0 otherwise) |
| p05_bytewise_copy | `probe_p05_none` (returns 5) |
| p06_bytewise_onepast | `probe_p06_none` (7 adjacent, 0 otherwise) |
| p07_dead_ptr_eq | `probe_p07_every` |
| p08_dead_ptr_copy | `probe_p08_none` (returns 0) |
| p09_dead_ptr_toint | `probe_p09_every` |
| p10_dead_ptr_deref | `probe_p10_every` |
| p11_null_plus_zero | `probe_p11_every` |
| p12_uninit_char_copy | `probe_p12_none` (returns 0) |
| p13_uninit_char_use | `probe_p13_every` |
| p14_uninit_long_use | `probe_p14_every` |
| p15_word_copy_partial | `probe_p15_none` (returns 42) |
| p16_dead_slot_reuse | `probe_p16_none` (returns 1 or 0) |
| p17_onepast_eq_char | `probe_p17_none` (returns 0) |
| p19_unexposed_guess | `probe_p19_every` |

The program is `mainProg body`: one function `main`, not exported, so the
environment calls it once (C11 5.1.2.2.1). Executions start from `start
body`, the activation of `main` that `Step.callIn` makes from the empty
memory; the call and the returned value's `retOut` event are the hosted
environment's. Behaviours are those of `Sem.Behaves`, so "every behaviour is
UB" covers divergence and environment faults too.

Translation conventions (each program's docstring notes the rest):

* every object whose address is taken (`&x`, an array) is a `scope` block
  opened where it is declared, and an initialiser is a store right after;
  other locals are spike variables;
* pointer casts between object types are the identity (spike pointers are
  untyped); `(uintptr_t)p` is `ptrToInt` and `(T *)u` is `intToPtr`;
  `(int)` of a small `long` is the identity (`retOut` carries the 64-bit
  value);
* `p + k` and `p[k]` are `ptrAdd` by the byte offset `k * sizeof *p`, with
  `sizeof(long)` 8 and `sizeof(char)` 1, and `p[k]` then loads;
* the null pointer constant is `intToPtr` of 0, and `(void)e;` assigns `e`
  to a scratch variable `_`;
* the operands of `==` are evaluated left to right (C leaves the order
  unspecified; no operand here has side effects other than exposure);
  `a || b` and `if (c) return e;` are `ite`.

The proofs use the semantics as defined: no statement of it is changed.
-/

set_option linter.unusedSimpArgs false

namespace VerifiedCC.Spike.WitnessProbes

open VerifiedCC.Sem

/-! ### Executions that avoid, or must reach, undefined behaviour -/

section Exec

variable {σ ε : Type}

/-- No execution from `s` reaches undefined behaviour, and every execution
from `s` that ends in a final state has a trace satisfying `R`. (With `R`
true of every trace this is only the absence of UB.) -/
def NoUB (L : LTS σ ε) (R : List ε → Prop) (s : σ) : Prop :=
  ∀ tr s', Star L s tr s' → ¬ L.ub s' ∧ (L.final s' → R tr)

theorem NoUB.intro {L : LTS σ ε} {R : List ε → Prop} {s : σ} (hub : ¬ L.ub s) (hf : L.final s → R [])
    (h : ∀ l s', L.step s l s' → NoUB L (fun tr => R (l.toList ++ tr)) s') : NoUB L R s := by
  intro tr s' hs
  cases hs with
  | refl => exact ⟨hub, hf⟩
  | step h₁ h₂ => exact h _ _ h₁ _ _ h₂

theorem NoUB.safe {L : LTS σ ε} {R : List ε → Prop} {s : σ} (h : NoUB L R s) : Safe L s := by
  intro tr hb
  cases hb with
  | ub hs hu => exact (h _ _ hs).1 hu

/-- Every terminating behaviour from `s` has a trace satisfying `R`. -/
theorem NoUB.term {L : LTS σ ε} {R : List ε → Prop} {s : σ} (h : NoUB L R s) {tr : List ε}
    (hb : Behaves L s (.term tr)) : R tr := by
  cases hb with
  | term hs hf => exact (h _ _ hs).2 hf

/-- Every execution from `s` reaches undefined behaviour: `s` is UB, or it
is not final, not an environment violation, not a fault, not a trap, has a step, and
every step leads to such a state. Inductive, so no execution runs forever
without reaching UB. -/
inductive MustUB (L : LTS σ ε) : σ → Prop
  | ub {s} : L.ub s → MustUB L s
  | step {s} : ¬ L.final s → ¬ L.envBad s → ¬ L.fault s → ¬ L.trap s → (∃ l s', L.step s l s') →
      (∀ l s', L.step s l s' → MustUB L s') → MustUB L s

/-- The UB states of `L` are dead ends. -/
def UBDead (L : LTS σ ε) : Prop :=
  ∀ s, L.ub s → ¬ L.final s ∧ ¬ L.envBad s ∧ ¬ L.fault s ∧ ¬ L.trap s ∧ ∀ l s', ¬ L.step s l s'

theorem MustUB.star {L : LTS σ ε} (hd : UBDead L) {s s' : σ} {tr : List ε} (hs : Star L s tr s')
    (h : MustUB L s) : MustUB L s' := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih =>
    cases h with
    | ub hu => exact absurd h₁ ((hd _ hu).2.2.2.2 _ _)
    | step _ _ _ _ _ hall => exact ih (hall _ _ h₁)

theorem MustUB.not_final {L : LTS σ ε} (hd : UBDead L) {s : σ} (h : MustUB L s) :
    ¬ L.final s ∧ ¬ L.envBad s ∧ ¬ L.fault s ∧ ¬ L.trap s ∧ ¬ L.Stuck s := by
  cases h with
  | ub hu => exact ⟨(hd _ hu).1, (hd _ hu).2.1, (hd _ hu).2.2.1, (hd _ hu).2.2.2.1, fun hst => hst.2.1 hu⟩
  | step hf he hfa htp hex _ =>
    obtain ⟨l, s', hs⟩ := hex
    exact ⟨hf, he, hfa, htp, fun hst => hst.2.2.2.2.2 l s' hs⟩

theorem MustUB.no_inf {L : LTS σ ε} (hd : UBDead L) {s : σ} (h : MustUB L s) (x : InfExec L s) : False := by
  induction h with
  | ub hu => exact (hd _ hu).2.2.2.2 _ _ (x.start ▸ x.steps 0)
  | step _ _ _ _ _ _ ih =>
    exact ih _ _ (x.start ▸ x.steps 0)
      ⟨fun n => x.st (n + 1), fun n => x.lbl (n + 1), rfl, fun n => x.steps (n + 1)⟩

/-- Every behaviour from a `MustUB` state is UB. -/
theorem MustUB.behaves {L : LTS σ ε} (hd : UBDead L) {s : σ} (h : MustUB L s) {b : Beh ε}
    (hb : Behaves L s b) : ∃ tr, b = .ub tr := by
  cases hb with
  | ub => exact ⟨_, rfl⟩
  | term hs hf => exact absurd hf (h.star hd hs |>.not_final hd).1
  | envBad hs hf => exact absurd hf (h.star hd hs |>.not_final hd).2.1
  | fault hs hf => exact absurd hf (h.star hd hs |>.not_final hd).2.2.1
  | trap hs hf => exact absurd hf (h.star hd hs |>.not_final hd).2.2.2.1
  | stuck hs hf => exact absurd hf (h.star hd hs |>.not_final hd).2.2.2.2
  | diverge hs x _ => exact (h.star hd hs).no_inf hd x |>.elim
  | react x _ => exact h.no_inf hd x |>.elim

/-- Some execution from a `MustUB` state reaches UB. -/
theorem MustUB.exists {L : LTS σ ε} {s : σ} (h : MustUB L s) : ∃ tr, Behaves L s (.ub tr) := by
  induction h with
  | ub hu => exact ⟨[], .ub (.refl _) hu⟩
  | step _ _ _ _ hex _ ih =>
    obtain ⟨l, s', hs⟩ := hex
    obtain ⟨tr, hb⟩ := ih l s' hs
    cases hb with
    | ub hs' hu => exact ⟨_, .ub (.step hs hs') hu⟩

end Exec

/-! ### The probes' programs and initial state -/

/-- A program of one function `main` with no parameters. `main` is not
exported: the hosted environment calls it once at program startup (C11
5.1.2.2.1), and cannot call it again. -/
def mainProg (body : Stmt) : Prog :=
  { funcs := [("main", { params := [], body, exported := false })], globals := [] }

/-- Program startup: the activation of `main`, as `Step.callIn` makes it,
from the empty memory. -/
def start (body : Stmt) : State := .run body .stop (bindParams [] []) [] Mem.empty

/-- The spike semantics of a probe: no globals (`genv` is empty). -/
abbrev PL (fm : FloatModel) (body : Stmt) : LTS State Event := lts fm (mainProg body) fun _ => none

/-! ### The verdicts

The statement of each probe theorem is one of these predicates;
`VerifiedCC/Spike/WitnessCheck.lean` checks, by elaboration, that every
probe's theorem has the predicate of its recorded verdict
(docs/design/CERBERUS-WITNESS.md, *Lean check*). -/

/-- The results `vs` are reachable and no execution reaches UB. -/
def Returns (fm : FloatModel) (body : Stmt) : List (BitVec 64) → Prop
  | [] => Safe (PL fm body) (start body)
  | v :: vs => Behaves (PL fm body) (start body) (.term [.retOut v]) ∧ Returns fm body vs

/-- Verdict `none`: the result `v`, and each of the results `vs`, is
reachable, no execution reaches UB, and every terminating execution
returns one of them (the list is exhaustive). -/
def VerdictNone (fm : FloatModel) (body : Stmt) (v : BitVec 64) (vs : List (BitVec 64)) : Prop :=
  Returns fm body (v :: vs) ∧
    ∀ tr, Behaves (PL fm body) (start body) (.term tr) → ∃ w ∈ v :: vs, tr = [.retOut w]

/-- Verdict `some`: some execution reaches UB, and another returns `v`. -/
def VerdictSome (fm : FloatModel) (body : Stmt) (v : BitVec 64) : Prop :=
  (∃ tr, Behaves (PL fm body) (start body) (.ub tr)) ∧
    Behaves (PL fm body) (start body) (.term [.retOut v])

/-- Verdict `every`: some execution reaches UB, and every behaviour is UB. -/
def VerdictEvery (fm : FloatModel) (body : Stmt) : Prop :=
  (∃ tr, Behaves (PL fm body) (start body) (.ub tr)) ∧
    ∀ b, Behaves (PL fm body) (start body) b → ∃ tr, b = .ub tr

theorem ubDead (fm : FloatModel) (body : Stmt) : UBDead (PL fm body) := by
  intro s hs
  cases s <;> simp [PL, lts] at hs
  refine ⟨by simp [lts], by simp [lts], by simp [lts], by simp [lts], fun l s' h => ?_⟩
  cases h

/-- Once `main` has returned, the environment can only break its contract:
it cannot call `main` again. This state is final, with the trace so far. -/
theorem noUB_wait (fm : FloatModel) (body : Stmt) {R : List Event → Prop} (m : Mem) (hR : R []) :
    NoUB (PL fm body) R (.wait [] m) := by
  refine NoUB.intro (by simp [PL, lts]) (fun _ => hR) fun l s' h => ?_
  cases h with
  | callIn _ hf hex =>
    simp [findFunc, mainProg, List.lookup] at hf
    split at hf <;> cases hf
    cases hex
  | envBad =>
    refine NoUB.intro (by simp [PL, lts]) (fun h => by simp [PL, lts] at h) fun l s' h => ?_
    cases h

theorem noUB_retv (fm : FloatModel) (body : Stmt) {R : List Event → Prop} (v : BitVec 64) (m : Mem)
    (hR : R [.retOut v]) : NoUB (PL fm body) R (.ret (.int v) [] m) := by
  refine NoUB.intro (by simp [PL, lts]) (fun h => by simp [PL, lts] at h) fun l s' h => ?_
  cases h with
  | retOut _ ha _ =>
    cases ha with
    | int ha' => cases ha'; exact noUB_wait fm body _ hR
  | retOutUB _ hn => exact absurd ⟨m, v, .int .nil⟩ hn

/-- A `return` of an integer from `main` is defined, and the run then
terminates with that integer. -/
theorem noUB_ret (fm : FloatModel) (body : Stmt) {R : List Event → Prop} (e : Expr) (k : Cont) (env : Locals)
    (m : Mem) (v : BitVec 64) (he : evalExpr env e = some (.int v)) (hR : R [.retOut v]) :
    NoUB (PL fm body) R (.run (.ret e) k env [] m) := by
  refine NoUB.intro (by simp [PL, lts]) (fun h => by simp [PL, lts] at h) fun l s' h => ?_
  cases h with
  | memUB hm => simp [MemOpUndefined, he] at hm
  | condUB hs => rcases hs with hs | hs <;> cases hs
  | ret _ hstk => obtain ⟨_, _, _, _, h⟩ := hstk; cases h
  | retUB _ hstk => obtain ⟨_, _, _, _, h⟩ := hstk; cases h
  | retTop he' _ ha =>
    rw [he] at he'; cases he'
    cases ha with
    | int ha' => cases ha'; exact noUB_retv fm body _ _ hR
  | retTopUB he' _ hn =>
    rw [he] at he'; cases he'
    exact absurd ⟨m, v, .int .nil⟩ hn

/-- A comparison yields `1` or `0`. -/
theorem eq_eval_mem (x y : BitVec 64) : BinOp.eq.eval x y ∈ [1, 0] := by
  simp only [BinOp.eval]; split <;> simp

/-- The trace of a run that returns one of `vs` from `main`. -/
def RetsIn (vs : List (BitVec 64)) (tr : List Event) : Prop := ∃ w ∈ vs, tr = [.retOut w]

theorem retsIn_of_mem {vs : List (BitVec 64)} {v : BitVec 64} (h : v ∈ vs) : RetsIn vs [.retOut v] :=
  ⟨v, h, rfl⟩


/-! ### One statement at a time -/

section Steps

variable {fm : FloatModel} {body : Stmt} {k : Cont} {env : Locals} {stk : List Frame} {m : Mem}
  {R : List Event → Prop}

local notation "St" => Step fm (mainProg body) (fun _ => none)
local notation "NU" => NoUB (PL fm body) R
local notation "MU" => MustUB (PL fm body)

theorem nu_run {s : Stmt} (h : ∀ l s', St (.run s k env stk m) l s' → NoUB (PL fm body) (fun tr => R (l.toList ++ tr)) s') :
    NU (.run s k env stk m) :=
  NoUB.intro (by simp [PL, lts]) (fun h => by simp [PL, lts] at h) h

theorem nu_seq {s₁ s₂ : Stmt} (h : NU (.run s₁ (.seq s₂ k) env stk m)) : NU (.run (.seq s₁ s₂) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | seq => exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_skipSeq {s : Stmt} (h : NU (.run s k env stk m)) : NU (.run .skip (.seq s k) env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | skipSeq => exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_skipLoop {c : Expr} {b : Stmt} (h : NU (.run (.loop c b) k env stk m)) :
    NU (.run .skip (.loop c b k) env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | skipLoop => exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_skipEnd {b : BlockId} (h : NU (.run .skip k env stk (freeAll m [b]))) :
    NU (.run .skip (.endScope b k) env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | skipEnd => exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_assign {x : Var} {e : Expr} {v : Val} (he : evalExpr env e = some v)
    (h : NU (.run .skip k (env.set x v) stk m)) : NU (.run (.assign x e) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | assign he' => rw [he] at he'; cases he'; exact h
    | memUB hm => simp [MemOpUndefined, he] at hm
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_ite {c : Expr} {s₁ s₂ : Stmt} {b : Bool} (hc : evalCond env m c = some b)
    (h : NU (.run (if b then s₁ else s₂) k env stk m)) : NU (.run (.ite c s₁ s₂) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | iteT hc' => rw [hc] at hc'; cases hc'; exact h
    | iteF hc' => rw [hc] at hc'; cases hc'; exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs hc' =>
      rcases hs with hs | hs <;> cases hs
      rw [hc] at hc'; cases hc'

theorem nu_loop {c : Expr} {s : Stmt} {b : Bool} (hc : evalCond env m c = some b)
    (h : NU (if b then .run s (.loop c s k) env stk m else .run .skip k env stk m)) :
    NU (.run (.loop c s) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | loopT hc' => rw [hc] at hc'; cases hc'; exact h
    | loopF hc' => rw [hc] at hc'; cases hc'; exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs hc' =>
      rcases hs with hs | hs <;> cases hs
      rw [hc] at hc'; cases hc'

theorem nu_scope {x : Var} {n : Nat} {s : Stmt} (hn : 0 < n) (hpl : ∃ pl, Mem.Consistent (m.alloc n).1 pl)
    (h : NU (.run s (.endScope (m.alloc n).2 k) (env.set x (.ptr (.blk (m.alloc n).2 0))) stk (m.alloc n).1)) :
    NU (.run (.scope x n s) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | scope => exact h
    | memUB hm => rcases hm with hm | hm
                  · omega
                  · exact absurd hpl hm
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_load {x : Var} {c : Mem.Chunk} {e : Expr}
    (hex : ∃ p m' v, evalPtr env e = some p ∧ Mem.Load m c p m' v)
    (h : ∀ p m' v, evalPtr env e = some p → Mem.Load m c p m' v → NU (.run .skip k (env.set x v) stk m')) :
    NU (.run (.load x c e) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | load hp hl => exact h _ _ _ hp hl
    | memUB hm => obtain ⟨p, m', v, hp, hl⟩ := hex; exact (hm p hp ⟨m', v, hl⟩).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_store {c : Mem.Chunk} {e₁ e₂ : Expr}
    (hex : ∃ p v m', evalPtr env e₁ = some p ∧ evalExpr env e₂ = some v ∧ Mem.Store m c p v m')
    (h : ∀ p v m', evalPtr env e₁ = some p → evalExpr env e₂ = some v → Mem.Store m c p v m' →
      NU (.run .skip k env stk m')) :
    NU (.run (.store c e₁ e₂) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | store hp hv hs => exact h _ _ _ hp hv hs
    | memUB hm => obtain ⟨p, v, m', hp, hv, hs⟩ := hex; exact (hm p v hp hv ⟨m', hs⟩).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_ptrAdd {x : Var} {e₁ e₂ : Expr}
    (hex : ∃ p n p', evalPtr env e₁ = some p ∧ evalInt env e₂ = some n ∧ Mem.PtrAdd m (m.norm p) n.toInt p')
    (h : ∀ p n p', evalPtr env e₁ = some p → evalInt env e₂ = some n → Mem.PtrAdd m (m.norm p) n.toInt p' →
      NU (.run .skip k (env.set x (.ptr p')) stk (m.commitAdd p n.toInt))) :
    NU (.run (.ptrAdd x e₁ e₂) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | ptrAdd hp hn ha => exact h _ _ _ hp hn ha
    | memUB hm => obtain ⟨p, n, p', hp, hn, ha⟩ := hex; exact (hm p n hp hn ⟨p', ha⟩).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_ptrToInt {x : Var} {e : Expr}
    (hex : ∃ p m' v, evalPtr env e = some p ∧ Mem.LivePtr m (m.norm p) ∧ Mem.PtrToInt m (m.norm p) m' v)
    (h : ∀ p m' v, evalPtr env e = some p → Mem.LivePtr m (m.norm p) → Mem.PtrToInt m (m.norm p) m' v →
      NU (.run .skip k (env.set x (.int v)) stk m')) :
    NU (.run (.ptrToInt x e) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | ptrToInt hp hl ht => exact h _ _ _ hp hl ht
    | memUB hm => obtain ⟨p, m', v, hp, hl, ht⟩ := hex; exact (hm p hp ⟨hl, m', v, ht⟩).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_intToPtr {x : Var} {e : Expr} {v : BitVec 64} (he : evalInt env e = some v)
    (h : ∀ p, Mem.IntToPtr m v p → NU (.run .skip k (env.set x (.ptr p)) stk m.bumpAmb)) :
    NU (.run (.intToPtr x e) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | intToPtr he' hi => rw [he] at he'; cases he'; exact h _ hi
    | memUB hm => simp [MemOpUndefined, he] at hm
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem nu_ptrEq {x : Var} {e₁ e₂ : Expr}
    (hex : ∃ p q r, evalPtr env e₁ = some p ∧ evalPtr env e₂ = some q ∧ Mem.PtrEq m (m.norm p) (m.norm q) r)
    (h : ∀ p q r, evalPtr env e₁ = some p → evalPtr env e₂ = some q → Mem.PtrEq m (m.norm p) (m.norm q) r →
      NU (.run .skip k (env.set x (.int (if r then 1 else 0))) stk (m.observe (m.norm p) (m.norm q) r))) :
    NU (.run (.ptrEq x e₁ e₂) k env stk m) :=
  nu_run fun l s' hs => by
    cases hs with
    | ptrEq hp hq hr => exact h _ _ _ hp hq hr
    | memUB hm => obtain ⟨p, q, r, hp, hq, hr⟩ := hex; exact (hm p q hp hq ⟨r, hr⟩).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

/-! Every execution reaches UB -/

theorem mu_run {s : Stmt} (hex : ∃ l s', St (.run s k env stk m) l s')
    (h : ∀ l s', St (.run s k env stk m) l s' → MU s') : MU (.run s k env stk m) :=
  .step (by simp [PL, lts]) (by simp [PL, lts]) (by simp [PL, lts]) (by simp [PL, lts]) hex h

theorem mu_wrong : MU .wrong := .ub (by simp [PL, lts])

theorem mu_seq {s₁ s₂ : Stmt} (h : MU (.run s₁ (.seq s₂ k) env stk m)) : MU (.run (.seq s₁ s₂) k env stk m) :=
  mu_run ⟨_, _, .seq⟩ fun l s' hs => by
    cases hs with
    | seq => exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_skipSeq {s : Stmt} (h : MU (.run s k env stk m)) : MU (.run .skip (.seq s k) env stk m) :=
  mu_run ⟨_, _, .skipSeq⟩ fun l s' hs => by
    cases hs with
    | skipSeq => exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_skipEnd {b : BlockId} (h : MU (.run .skip k env stk (freeAll m [b]))) :
    MU (.run .skip (.endScope b k) env stk m) :=
  mu_run ⟨_, _, .skipEnd⟩ fun l s' hs => by
    cases hs with
    | skipEnd => exact h
    | memUB hm => exact (hm : False).elim
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_assign {x : Var} {e : Expr} (h : ∀ v, evalExpr env e = some v → MU (.run .skip k (env.set x v) stk m)) :
    MU (.run (.assign x e) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · cases he : evalExpr env e with
    | none => exact ⟨_, _, .memUB (by simp [MemOpUndefined, he])⟩
    | some v => exact ⟨_, _, .assign he⟩
  · cases hs with
    | assign he => exact h _ he
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_scope {x : Var} {n : Nat} {s : Stmt}
    (h : 0 < n → (∃ pl, Mem.Consistent (m.alloc n).1 pl) →
      MU (.run s (.endScope (m.alloc n).2 k) (env.set x (.ptr (.blk (m.alloc n).2 0))) stk (m.alloc n).1)) :
    MU (.run (.scope x n s) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · by_cases hc : 0 < n ∧ ∃ pl, Mem.Consistent (m.alloc n).1 pl
    · exact ⟨_, _, .scope hc.1 hc.2⟩
    · refine ⟨_, _, .memUB ?_⟩
      by_cases hn : n = 0
      · exact Or.inl hn
      · exact Or.inr fun hp => hc ⟨by omega, hp⟩
  · cases hs with
    | scope hn hp => exact h hn hp
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_load {x : Var} {c : Mem.Chunk} {e : Expr}
    (h : ∀ p m' v, evalPtr env e = some p → Mem.Load m c p m' v → MU (.run .skip k (env.set x v) stk m')) :
    MU (.run (.load x c e) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · by_cases hx : ∃ p m' v, evalPtr env e = some p ∧ Mem.Load m c p m' v
    · obtain ⟨p, m', v, hp, hl⟩ := hx; exact ⟨_, _, .load hp hl⟩
    · exact ⟨_, _, .memUB fun p hp ⟨m', v, hl⟩ => hx ⟨p, m', v, hp, hl⟩⟩
  · cases hs with
    | load hp hl => exact h _ _ _ hp hl
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_store {c : Mem.Chunk} {e₁ e₂ : Expr}
    (h : ∀ p v m', evalPtr env e₁ = some p → evalExpr env e₂ = some v → Mem.Store m c p v m' →
      MU (.run .skip k env stk m')) :
    MU (.run (.store c e₁ e₂) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · by_cases hx : ∃ p v m', evalPtr env e₁ = some p ∧ evalExpr env e₂ = some v ∧ Mem.Store m c p v m'
    · obtain ⟨p, v, m', hp, hv, hs⟩ := hx; exact ⟨_, _, .store hp hv hs⟩
    · exact ⟨_, _, .memUB fun p v hp hv ⟨m', hs⟩ => hx ⟨p, v, m', hp, hv, hs⟩⟩
  · cases hs with
    | store hp hv hs => exact h _ _ _ hp hv hs
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_ptrAdd {x : Var} {e₁ e₂ : Expr}
    (h : ∀ p n p', evalPtr env e₁ = some p → evalInt env e₂ = some n → Mem.PtrAdd m (m.norm p) n.toInt p' →
      MU (.run .skip k (env.set x (.ptr p')) stk (m.commitAdd p n.toInt))) :
    MU (.run (.ptrAdd x e₁ e₂) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · by_cases hx : ∃ p n p', evalPtr env e₁ = some p ∧ evalInt env e₂ = some n ∧ Mem.PtrAdd m (m.norm p) n.toInt p'
    · obtain ⟨p, n, p', hp, hn, ha⟩ := hx; exact ⟨_, _, .ptrAdd hp hn ha⟩
    · exact ⟨_, _, .memUB fun p n hp hn ⟨p', ha⟩ => hx ⟨p, n, p', hp, hn, ha⟩⟩
  · cases hs with
    | ptrAdd hp hn ha => exact h _ _ _ hp hn ha
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_ptrToInt {x : Var} {e : Expr}
    (h : ∀ p m' v, evalPtr env e = some p → Mem.LivePtr m (m.norm p) → Mem.PtrToInt m (m.norm p) m' v →
      MU (.run .skip k (env.set x (.int v)) stk m')) :
    MU (.run (.ptrToInt x e) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · by_cases hx : ∃ p m' v, evalPtr env e = some p ∧ Mem.LivePtr m (m.norm p) ∧ Mem.PtrToInt m (m.norm p) m' v
    · obtain ⟨p, m', v, hp, hl, ht⟩ := hx; exact ⟨_, _, .ptrToInt hp hl ht⟩
    · exact ⟨_, _, .memUB fun p hp ⟨hl, m', v, ht⟩ => hx ⟨p, m', v, hp, hl, ht⟩⟩
  · cases hs with
    | ptrToInt hp hl ht => exact h _ _ _ hp hl ht
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_intToPtr {x : Var} {e : Expr} (hw : ∀ v, evalInt env e = some v → ∃ p, Mem.IntToPtr m v p)
    (h : ∀ v p, evalInt env e = some v → Mem.IntToPtr m v p → MU (.run .skip k (env.set x (.ptr p)) stk m.bumpAmb)) :
    MU (.run (.intToPtr x e) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · cases he : evalInt env e with
    | none => exact ⟨_, _, .memUB he⟩
    | some v => obtain ⟨p, hp⟩ := hw v he; exact ⟨_, _, .intToPtr he hp⟩
  · cases hs with
    | intToPtr he hi => exact h _ _ he hi
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

theorem mu_ptrEq {x : Var} {e₁ e₂ : Expr}
    (h : ∀ p q r, evalPtr env e₁ = some p → evalPtr env e₂ = some q → Mem.PtrEq m (m.norm p) (m.norm q) r →
      MU (.run .skip k (env.set x (.int (if r then 1 else 0))) stk (m.observe (m.norm p) (m.norm q) r))) :
    MU (.run (.ptrEq x e₁ e₂) k env stk m) := by
  refine mu_run ?_ fun l s' hs => ?_
  · by_cases hx : ∃ p q r, evalPtr env e₁ = some p ∧ evalPtr env e₂ = some q ∧ Mem.PtrEq m (m.norm p) (m.norm q) r
    · obtain ⟨p, q, r, hp, hq, hr⟩ := hx; exact ⟨_, _, .ptrEq hp hq hr⟩
    · exact ⟨_, _, .memUB fun p q hp hq ⟨r, hr⟩ => hx ⟨p, q, r, hp, hq, hr⟩⟩
  · cases hs with
    | ptrEq hp hq hr => exact h _ _ _ hp hq hr
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs

/-- A condition on an indeterminate value is UB. -/
theorem mu_ite_ub {c : Expr} {s₁ s₂ : Stmt} (hc : evalCond env m c = none) :
    MU (.run (.ite c s₁ s₂) k env stk m) :=
  mu_run ⟨_, _, .condUB (body := .skip) (Or.inl rfl) hc⟩ fun l s' hs => by
    cases hs with
    | iteT hc' => rw [hc] at hc'; cases hc'
    | iteF hc' => rw [hc] at hc'; cases hc'
    | memUB => exact mu_wrong
    | condUB => exact mu_wrong

/-- A `return` whose expression is undefined is UB. -/
theorem mu_ret_ub {e : Expr} (he : evalExpr env e = none) : MU (.run (.ret e) k env stk m) :=
  mu_run ⟨_, _, .memUB he⟩ fun l s' hs => by
    cases hs with
    | memUB => exact mu_wrong
    | condUB hs => rcases hs with hs | hs <;> cases hs
    | ret he' => rw [he] at he'; cases he'
    | retUB he' => rw [he] at he'; cases he'
    | retTop he' => rw [he] at he'; cases he'
    | retTopUB he' => rw [he] at he'; cases he'

end Steps

/-! ### Memory helpers -/

theorem store_blk_inv {m m' : Mem} {c : Mem.Chunk} {b off : Nat} {v : Val} (h : Mem.Store m c (.blk b off) v m') :
    ∃ blk bs, m.blocks b = some blk ∧ blk.alive ∧ off + c.size ≤ blk.size ∧ Mem.encode c v = some bs ∧
      m' = m.update b (Mem.setBytes blk off bs) := by
  cases h with
  | mk hr hb he =>
    cases hr with
    | blk hb' hal hsz _ => rw [hb'] at hb; cases hb; exact ⟨_, _, hb', hal, hsz, he, rfl⟩

theorem load_blk_inv {m m' : Mem} {c : Mem.Chunk} {b off : Nat} {v : Val} (h : Mem.Load m c (.blk b off) m' v) :
    ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ off + c.size ≤ blk.size ∧
      Mem.Decode m c (Mem.getBytes blk off c.size) m' v := by
  cases h with
  | mk hr hb hd =>
    cases hr with
    | blk hb' hal hsz _ => rw [hb'] at hb; cases hb; exact ⟨_, hb', hal, hsz, hd⟩

theorem ptrToInt_blk_inv {m m' : Mem} {b off : Nat} {v : BitVec 64} (h : Mem.PtrToInt m (.blk b off) m' v) :
    ∃ blk a m₁ blk₁, m.blocks b = some blk ∧ off ≤ blk.size ∧ Mem.Reveal m b m₁ a ∧ m₁.blocks b = some blk₁ ∧
      m' = m₁.update b { blk₁ with exposed := true } ∧ v = BitVec.ofNat 64 (a + off) := by
  cases h with
  | blk hb hoff he => cases he with
    | mk hr hb₁ => exact ⟨_, _, _, _, hb, hoff, hr, hb₁, rfl, rfl⟩

theorem reveal_inv {m m₁ : Mem} {b a : Nat} (h : Mem.Reveal m b m₁ a) :
    ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ ((blk.addr = some a ∧ m₁ = m) ∨
      (blk.addr = none ∧ Mem.ValidAddr m b blk a ∧ m₁ = m.update b { blk with addr := some a })) := by
  cases h with
  | known hb hal ha => exact ⟨_, hb, hal, .inl ⟨ha, rfl⟩⟩
  | fresh hb hal ha hv => exact ⟨_, hb, hal, .inr ⟨ha, hv, rfl⟩⟩

/-- Every behaviour from a `MustUB` state is UB, and there is one. -/
theorem everyUB {fm : FloatModel} {body : Stmt} {s : State} (h : MustUB (PL fm body) s) :
    (∃ tr, Behaves (PL fm body) s (.ub tr)) ∧ ∀ b, Behaves (PL fm body) s b → ∃ tr, b = .ub tr :=
  ⟨h.exists, fun _ hb => h.behaves (ubDead fm body) hb⟩

/-- Bytes with no pointer fragment expose nothing. -/
theorem exposeFrags_noFrag_inv {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m')
    (hf : bs.all (fun x => !Examples.isFrag x) = true) : m' = m := by
  induction h with
  | nil => rfl
  | fragLive => simp [Examples.isFrag] at hf
  | fragDead => simp [Examples.isFrag] at hf
  | other _ _ ih => simp only [List.all_cons, Bool.and_eq_true] at hf; exact ih hf.2

/-- Bytes with no pointer fragment reveal nothing. -/
theorem revealFrags_noFrag_inv {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m')
    (hf : bs.all (fun x => !Examples.isFrag x) = true) : m' = m := by
  induction h with
  | nil => rfl
  | fragLive => simp [Examples.isFrag] at hf
  | fragDead => simp [Examples.isFrag] at hf
  | other _ _ ih => simp only [List.all_cons, Bool.and_eq_true] at hf; exact ih hf.2

/-- Pointer equality of two live pointers into different blocks, at least
one unrevealed, always has an outcome. -/
theorem ptrEq_exists_unknown {m : Mem} {p q : Ptr} (hp : Mem.LivePtr m p) (hq : Mem.LivePtr m q)
    (hne : ∀ b o₁ o₂, ¬ (p = .blk b o₁ ∧ q = .blk b o₂)) (hn : Mem.ptrAddr m p = none ∨ Mem.ptrAddr m q = none) :
    ∃ r, Mem.PtrEq m p q r := by
  by_cases hm : Mem.MayAlias m p q
  · exact ⟨true, .unknownMay hp hq hne hn hm hm⟩
  · exact ⟨false, .unknownNe hp hq hne hn hm⟩

/-- Pointers into two blocks at offsets that differ modulo the block
alignment never share an address. -/
theorem not_mayAlias_mod {m : Mem} {b₁ b₂ o₁ o₂ : Nat} {blk₁ blk₂ : Block} (h₁ : m.blocks b₁ = some blk₁)
    (h₂ : m.blocks b₂ = some blk₂) (ho : o₁ % 8 ≠ o₂ % 8) : ¬ Mem.MayAlias m (.blk b₁ o₁) (.blk b₂ o₂) := by
  rintro ⟨pl, ⟨hblk, -, -⟩, he⟩
  have a₁ := (hblk b₁ _ h₁).1
  have a₂ := (hblk b₂ _ h₂).1
  have he' : pl b₁ + o₁ = pl b₂ + o₂ := of_decide_eq_true he
  simp only [VerifiedCC.Spike.blockAlign] at a₁ a₂
  omega

/-- Pointers into two blocks, one with an unrevealed address, at offsets
that differ modulo the block alignment compare unequal. -/
theorem ptrEq_mod_false {m : Mem} {b₁ b₂ o₁ o₂ : Nat} {blk₁ blk₂ : Block} {r : Bool} (hne : b₁ ≠ b₂)
    (h₁ : m.blocks b₁ = some blk₁) (h₂ : m.blocks b₂ = some blk₂) (ha : blk₁.addr = none)
    (ho : o₁ % 8 ≠ o₂ % 8) (h : Mem.PtrEq m (.blk b₁ o₁) (.blk b₂ o₂) r) : r = false := by
  cases h with
  | sameBlock => exact absurd rfl hne
  | known _ _ _ ha' => simp [Mem.ptrAddr, h₁, ha] at ha'
  | unknownNe => rfl
  | unknownMay _ _ _ _ hm _ => exact absurd hm (not_mayAlias_mod h₁ h₂ ho)

/-- Converting a pointer into a live block of a memory with a consistent
placement always succeeds. -/
theorem ptrToInt_exists {m : Mem} {pl : BlockId → Nat} (hc : Mem.Consistent m pl) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive) (hd : blk.died = none) {off : Nat} (ho : off ≤ blk.size) :
    ∃ m' v, Mem.PtrToInt m (.blk b off) m' v := by
  obtain ⟨m₁, a, hr⟩ := Mem.reveal_of_consistent hc hb hal hd
  have : ∃ blk₁, m₁.blocks b = some blk₁ := by
    cases hr with
    | known => exact ⟨_, hb⟩
    | fresh => exact ⟨_, Bridge.update_self _ _ _⟩
  obtain ⟨blk₁, hb₁⟩ := this
  exact ⟨_, _, .blk hb ho (.mk hr hb₁)⟩

/-- A pointer-to-integer conversion of a pointer into a live block of a
memory with a consistent placement. -/
theorem nu_ptrToInt_blk {fm : FloatModel} {body : Stmt} {R : List Event → Prop} {k : Cont} {env : Locals} {stk : List Frame} {m : Mem}
    {x : Var} {e : Expr} {pl : BlockId → Nat} {b off : Nat} {blk : Block} (hc : Mem.Consistent m pl)
    (hp : evalPtr env e = some (.blk b off)) (hb : m.blocks b = some blk) (hal : blk.alive) (hd : blk.died = none)
    (ho : off ≤ blk.size)
    (h : ∀ m' v, Mem.PtrToInt m (.blk b off) m' v → NoUB (PL fm body) R (.run .skip k (env.set x (.int v)) stk m')) :
    NoUB (PL fm body) R (.run (.ptrToInt x e) k env stk m) := by
  obtain ⟨m', v, ht⟩ := ptrToInt_exists hc hb hal hd ho
  refine nu_ptrToInt ⟨_, m', v, hp, ⟨blk, hb, hal⟩, ht⟩ fun p m' v hp' _ ht' => ?_
  rw [hp] at hp'; cases hp'
  exact h _ _ ht'

theorem commitAdd_blk (m : Mem) (b off : Nat) (k : Int) : m.commitAdd (.blk b off) k = m := by
  unfold Mem.commitAdd Mem.commit; split <;> rfl

theorem intBytes_ints (m : Mem) : ∀ ws : List (BitVec 8), Mem.intBytes m (ws.map .int) = some ws
  | [] => rfl
  | w :: ws => by
    have := intBytes_ints m ws
    simp only [Mem.intBytes, List.map_cons, List.mapM_cons] at this ⊢
    simp [this, Mem.intByte]

theorem noFrag_ints (ws : List (BitVec 8)) : (ws.map AByte.int).all (fun x => !Examples.isFrag x) = true := by
  simp [Examples.isFrag]

/-- Integer bytes decode, as anything but a pointer, to their integer, and
change nothing. -/
theorem decode_ints {m m' : Mem} {c : Mem.Chunk} {ws : List (BitVec 8)} {v : Val} (hc : c ≠ .ptr)
    (h : Mem.Decode m c (ws.map .int) m' v) : m' = m ∧ v = .int (Mem.ofBytes ws) := by
  cases h with
  | ptrWhole => exact absurd rfl hc
  | ptrInts => exact absurd rfl hc
  | int _ hx hi =>
    have := exposeFrags_noFrag_inv hx (noFrag_ints ws); subst this
    rw [intBytes_ints] at hi; cases hi; exact ⟨rfl, rfl⟩
  | indet _ hx hi =>
    have := exposeFrags_noFrag_inv hx (noFrag_ints ws); subst this
    rw [intBytes_ints] at hi; cases hi
  | ptrIndet => exact absurd rfl hc

theorem decode_ints_ex (m : Mem) {c : Mem.Chunk} (ws : List (BitVec 8)) (hc : c ≠ .ptr) :
    Mem.Decode m c (ws.map .int) m (.int (Mem.ofBytes ws)) :=
  .int hc (Examples.exposeFrags_noFrag (noFrag_ints ws)) (intBytes_ints m ws)

theorem getBytes_setBytes (B : Block) (off : Nat) (bs : List AByte) :
    Mem.getBytes (Mem.setBytes B off bs) off bs.length = bs := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h₁ h₂
  simp [Mem.getBytes, Mem.setBytes] at h₁ ⊢
  simp [h₁]

theorem wf_empty : Mem.empty.WF :=
  ⟨fun _ _ => rfl, fun _ _ h _ => (by cases h), fun _ _ h _ => (by cases h), fun _ => 8, ⟨fun _ _ h => (by cases h),
    fun _ _ _ _ _ h => (by cases h), by simp [Mem.empty]⟩⟩

section BlkSteps

variable {fm : FloatModel} {body : Stmt} {k : Cont} {env : Locals} {stk : List Frame} {m : Mem}
  {R : List Event → Prop}

local notation "NU" => NoUB (PL fm body) R

theorem nu_ptrAdd_blk {x : Var} {e₁ e₂ : Expr} {b off : Nat} {n : BitVec 64} {B : Block}
    (hp : evalPtr env e₁ = some (.blk b off)) (hn : evalInt env e₂ = some n) (hb : m.blocks b = some B)
    (hal : B.alive) (h0 : 0 ≤ (off : Int) + n.toInt) (h1 : (off : Int) + n.toInt ≤ B.size)
    (h : NU (.run .skip k (env.set x (.ptr (.blk b ((off : Int) + n.toInt).toNat))) stk m)) :
    NU (.run (.ptrAdd x e₁ e₂) k env stk m) := by
  refine nu_ptrAdd ⟨_, _, _, hp, hn, .blk hb hal h0 h1⟩ fun p n' p' hp' hn' ha => ?_
  rw [hp] at hp'; cases hp'; rw [hn] at hn'; cases hn'
  cases ha with
  | blk hb' => rw [hb] at hb'; cases hb'; rw [commitAdd_blk]; exact h

theorem nu_ptrToInt_known {x : Var} {e : Expr} {b off A : Nat} {B : Block} (hw : m.WF)
    (hp : evalPtr env e = some (.blk b off)) (hb : m.blocks b = some B) (hal : B.alive) (ha : B.addr = some A)
    (ho : off ≤ B.size)
    (h : (m.update b { B with exposed := true }).WF →
      NU (.run .skip k (env.set x (.int (BitVec.ofNat 64 (A + off)))) stk (m.update b { B with exposed := true }))) :
    NU (.run (.ptrToInt x e) k env stk m) := by
  have ht₀ : Mem.PtrToInt m (.blk b off) _ _ := .blk hb ho (.mk (.known hb hal ha) hb)
  refine nu_ptrToInt ⟨_, _, _, hp, ⟨B, hb, hal⟩, ht₀⟩ fun p m' v hp' _ ht => ?_
  rw [hp] at hp'; cases hp'
  obtain ⟨blk, a, m₁, blk₁, hb', -, hr, hb₁, rfl, rfl⟩ := ptrToInt_blk_inv ht
  obtain ⟨blk', hb'', -, ⟨ha', rfl⟩ | ⟨ha', -, rfl⟩⟩ := reveal_inv hr
  · rw [hb] at hb'' hb₁; cases hb''; cases hb₁; rw [ha] at ha'; cases ha'
    exact h (Mem.ptrToInt_pres ht₀ hw).1
  · rw [hb] at hb''; cases hb''; rw [ha] at ha'; cases ha'

theorem nu_ptrToInt_fresh {x : Var} {e : Expr} {b off : Nat} {B : Block} (hw : m.WF)
    (hp : evalPtr env e = some (.blk b off)) (hb : m.blocks b = some B) (hal : B.alive) (ha : B.addr = none)
    (ho : off ≤ B.size)
    (h : ∀ a, Mem.ValidAddr m b B a →
      ((m.update b { B with addr := some a }).update b { { B with addr := some a } with exposed := true }).WF →
      NU (.run .skip k (env.set x (.int (BitVec.ofNat 64 (a + off)))) stk
        ((m.update b { B with addr := some a }).update b { { B with addr := some a } with exposed := true }))) :
    NU (.run (.ptrToInt x e) k env stk m) := by
  obtain ⟨pl, hc⟩ := hw.consistent
  obtain ⟨m', v, ht⟩ := ptrToInt_exists hc hb hal (hw.died b B hb hal) ho
  refine nu_ptrToInt ⟨_, m', v, hp, ⟨B, hb, hal⟩, ht⟩ fun p m' v hp' _ ht => ?_
  rw [hp] at hp'; cases hp'
  have hw' := (Mem.ptrToInt_pres ht hw).1
  obtain ⟨blk, a, m₁, blk₁, hb', -, hr, hb₁, rfl, rfl⟩ := ptrToInt_blk_inv ht
  obtain ⟨blk', hb'', -, ⟨ha', rfl⟩ | ⟨ha', hv, rfl⟩⟩ := reveal_inv hr
  · rw [hb] at hb''; cases hb''; rw [ha] at ha'; cases ha'
  · rw [hb] at hb''; cases hb''; rw [Bridge.update_self] at hb₁; cases hb₁; exact h a hv hw'

theorem nu_store_blk {c : Mem.Chunk} {e₁ e₂ : Expr} {b off : Nat} {v : Val} {B : Block} {bs : List AByte}
    (hw : m.WF) (hp : evalPtr env e₁ = some (.blk b off)) (hv : evalExpr env e₂ = some v) (hb : m.blocks b = some B)
    (hal : B.alive) (hsz : off + c.size ≤ B.size) (h8 : off % c.size = 0) (he : Mem.encode c v = some bs)
    (h : (m.update b (Mem.setBytes B off bs)).WF → NU (.run .skip k env stk (m.update b (Mem.setBytes B off bs)))) :
    NU (.run (.store c e₁ e₂) k env stk m) := by
  have hs₀ : Mem.Store m c (.blk b off) v _ := .mk (.blk hb hal hsz h8) hb he
  refine nu_store ⟨_, _, _, hp, hv, hs₀⟩ fun p v' m' hp' hv' hs => ?_
  rw [hp] at hp'; cases hp'; rw [hv] at hv'; cases hv'
  obtain ⟨blk, bs', hb', -, -, he', rfl⟩ := store_blk_inv hs
  rw [hb] at hb'; cases hb'; rw [he] at he'; cases he'; exact h (Mem.store_pres hs₀ hw).1

theorem nu_load_blk {x : Var} {c : Mem.Chunk} {e : Expr} {b off : Nat} {B : Block} (hw : m.WF)
    (hp : evalPtr env e = some (.blk b off)) (hb : m.blocks b = some B)
    (hal : B.alive) (hsz : off + c.size ≤ B.size) (h8 : off % c.size = 0)
    (hex : ∃ m' v, Mem.Decode m c (Mem.getBytes B off c.size) m' v)
    (h : ∀ m' v, Mem.Decode m c (Mem.getBytes B off c.size) m' v → m'.WF → NU (.run .skip k (env.set x v) stk m')) :
    NU (.run (.load x c e) k env stk m) := by
  obtain ⟨m', v, hd⟩ := hex
  refine nu_load ⟨_, _, _, hp, .mk (.blk hb hal hsz h8) hb hd⟩ fun p m' v hp' hl => ?_
  rw [hp] at hp'; cases hp'
  have hw' := (Mem.load_pres hl hw).1
  obtain ⟨blk, hb', -, -, hd'⟩ := load_blk_inv hl
  rw [hb] at hb'; cases hb'; exact h _ _ hd' hw'

/-- A load of integer bytes. -/
theorem nu_load_ints {x : Var} {c : Mem.Chunk} {e : Expr} {b off : Nat} {B : Block} {ws : List (BitVec 8)}
    (hw : m.WF) (hc : c ≠ .ptr) (hp : evalPtr env e = some (.blk b off)) (hb : m.blocks b = some B)
    (hal : B.alive) (hsz : off + c.size ≤ B.size) (h8 : off % c.size = 0)
    (hbs : Mem.getBytes B off c.size = ws.map .int)
    (h : NU (.run .skip k (env.set x (.int (Mem.ofBytes ws))) stk m)) :
    NU (.run (.load x c e) k env stk m) :=
  nu_load_blk hw hp hb hal hsz h8 ⟨_, _, hbs ▸ decode_ints_ex m ws hc⟩ fun m' v hd _ => by
    rw [hbs] at hd; obtain ⟨rfl, rfl⟩ := decode_ints hc hd; exact h

theorem nu_scope_wf {x : Var} {n : Nat} {s : Stmt} (hw : m.WF) (hn : 0 < n)
    (hpl : ∃ pl, Mem.Consistent (m.alloc n).1 pl)
    (h : (m.alloc n).1.WF →
      NU (.run s (.endScope (m.alloc n).2 k) (env.set x (.ptr (.blk (m.alloc n).2 0))) stk (m.alloc n).1)) :
    NU (.run (.scope x n s) k env stk m) :=
  nu_scope hn hpl (h (Mem.alloc_pres hw hn hpl).1)

end BlkSteps

/-- Simplification set for the probes' concrete memories and locals. -/
local macro "msimp" : tactic => `(tactic| simp (config := { contextual := true }) [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free,
  Mem.setBytes, Mem.bumpAmb, Mem.observe, Mem.norm, freeAll, Cont.scopes, Locals.set, bindParams, evalPtr,
  evalInt, evalExpr, evalCond, Mem.encode, Mem.getBytes, Mem.blockSize, Mem.aliveB, Mem.isAlive, Mem.LivePtr,
  Mem.Chunk.size, Mem.intBytes, Mem.intByte, Mem.intAByte, Mem.ptrAddr] at *)

/-- A silent execution to a `return` of an integer from `main`, after which
every block is dead, terminates with that integer. -/
theorem term_of_ret {fm : FloatModel} {body : Stmt} {s : State} {e : Expr} {k : Cont} {env : Locals} {m : Mem}
    {v : BitVec 64} (hs : Star (PL fm body) s [] (.run (.ret e) k env [] m)) (he : evalExpr env e = some (.int v))
    (hd : ∀ b blk, (freeAll m k.scopes).blocks b = some blk → blk.alive = false) :
    Behaves (PL fm body) s (.term [.retOut v]) := by
  have h := hs.trans (Examples.Star.silent (.retTop he (by simp) (.int .nil))
    (Examples.Star.event (.retOut (by simp) (.int .nil) (Examples.closure_dead hd)) (.refl _)))
  exact .term h (by simp [PL, lts])

/-- `msimp` at one hypothesis. -/
local macro "msimp_at " h:ident : tactic => `(tactic| simp [Mem.alloc, Mem.update,
  Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, Mem.observe, freeAll, Cont.scopes]
  at $h:ident)

/-- Every block of a small concrete memory is dead. -/
local macro "all_dead" : tactic => `(tactic|
  ((intro b blk hb
    simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb,
      Mem.observe, freeAll, Cont.scopes] at hb
    repeat' split at hb) <;>
   first | (cases hb; done) | (cases hb; rfl) | (exfalso; omega) | simp_all))

/-- Discharges the conditions of `Examples.consistent_of` for small concrete
memories (blocks `0` to `2`). -/
local macro "place" : tactic => `(tactic| first
  | (intro b blk hb
     by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> by_cases h2 : b = 2 <;>
       (try subst h0) <;> (try subst h1) <;> (try subst h2) <;>
       simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes,
         Mem.bumpAmb, Mem.observe, freeAll, Cont.scopes, *] at hb <;> subst_vars <;> simp [VerifiedCC.Spike.blockAlign])
  | (intro b b' blk blk' hne hb hb' ho ho'
     by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> by_cases h2 : b = 2 <;>
       by_cases h0' : b' = 0 <;> by_cases h1' : b' = 1 <;> by_cases h2' : b' = 2 <;>
       (try subst h0) <;> (try subst h1) <;> (try subst h2) <;>
       (try subst h0') <;> (try subst h1') <;> (try subst h2') <;>
       simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes,
         Mem.bumpAmb, Mem.observe, freeAll, Cont.scopes, *] at hb hb' hne <;> subst_vars <;>
       simp_all [Mem.lifetimesOverlap]))

/-- Takes the deterministic control and assignment steps. -/
local macro "nu_auto" : tactic => `(tactic| repeat (first
  | apply nu_seq
  | apply nu_skipSeq
  | apply nu_skipEnd
  | apply nu_skipLoop
  | apply nu_assign rfl))

/-- The same for `MustUB`. -/
local macro "mu_auto" : tactic => `(tactic| repeat (first
  | apply mu_seq
  | apply mu_skipSeq
  | apply mu_skipEnd
  | (apply mu_assign; intro _ hv; cases hv)))

/-! ## The probes -/

/-- A placement of p03, p04 and p06's two objects: `x` at 8, `y` at `ya`. -/
def plXY (ya : Nat) : BlockId → Nat := fun b => if b = 0 then 8 else ya

/-- The adjacency test with `x` at 8 and `y` at 16: the first comparison
holds, so `lo = &x` and `hi = &y`. Leaves the execution at the rest of the
program. -/
local macro "adj_prefix" : tactic => `(tactic| (
  refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent (.scope (by decide) ⟨plXY 16, Examples.consistent_of rfl (by place) (by place)⟩) ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.ptrToInt (p := .blk 0 8) rfl ⟨_, rfl, rfl⟩
    (.blk (a := 8) rfl (by decide) (.mk (.fresh rfl rfl rfl (Examples.validAddr_of (fun b' blk' hne hb => by
      have hne' : b' ≠ 0 := hne; msimp; split at hb <;> (try (cases hb; rfl)) <;> simp_all) (by decide) (by decide) (by decide)
      (plXY 16) (Examples.consistent_of rfl (by place) (by place)) rfl)) rfl))) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.ptrToInt (p := .blk 1 0) rfl ⟨_, rfl, rfl⟩
    (.blk (a := 16) rfl (by decide) (.mk (.fresh rfl rfl rfl ⟨by decide, by decide, by decide,
      fun b' blk' a' hne hb ha _ => by
        have hne' : b' ≠ 1 := hne
        by_cases h0 : b' = 0
        · subst h0; msimp_at hb; subst hb; simp at ha; subst ha; decide
        · msimp_at hb; simp [h0, hne'] at hb,
      plXY 16, Examples.consistent_of rfl (by place) (by place), rfl⟩) rfl))) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent (.iteT rfl) ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.assign rfl) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent (.assign rfl) ?_
  refine Examples.Star.silent .skipSeq ?_))

section Probes

variable (fm : FloatModel)

/-! ### p08_dead_ptr_copy (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p08_dead_ptr_copy.c`, the C source that the
translation `p08` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p08_source_sha256 : String :=
  "1cb0d943aaaffd17660709901886a4373ceac6e0719ce0ea2f288dfa981fbf44"

/-- ```
int main(void) {
  long *p, *q;              // locals p, q (no address taken)
  { long x = 0; p = &x; }
  q = p;
  (void)q;
  return 0;
}
``` -/
def p08 : Stmt :=
  .seq (.scope "x" 8                                  -- { long x
    (.seq (.store .i64 (.var "x") (.const 0))         --   = 0;
      (.assign "p" (.var "x"))))                      --   p = &x; }
  (.seq (.assign "q" (.var "p"))                      -- q = p;
  (.seq (.assign "_" (.var "q"))                      -- (void)q;
    (.ret (.const 0))))                               -- return 0;

theorem p08_noUB : NoUB (PL fm p08) (RetsIn [0]) (start p08) := by
  unfold start p08
  apply nu_seq
  apply nu_scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
  apply nu_seq
  apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl⟩
  intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  cases hb; cases he
  nu_auto
  exact noUB_ret _ _ _ _ _ _ 0 rfl (retsIn_of_mem (by decide))

theorem probe_p08_none : VerdictNone fm p08 0 [] := by
  show (Behaves (PL fm p08) (start p08) (.term [.retOut 0]) ∧ Safe (PL fm p08) (start p08)) ∧
      ∀ tr, Behaves (PL fm p08) (start p08) (.term tr) → ∃ w ∈ [0], tr = [.retOut w]
  refine ⟨⟨?_, (p08_noUB fm).safe⟩, fun _ hb => (p08_noUB fm).term hb⟩
  apply term_of_ret
  · unfold start p08
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipEnd ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    exact .refl _
  · rfl
  · all_dead

/-! ### p10_dead_ptr_deref (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p10_dead_ptr_deref.c`, the C source that the
translation `p10` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p10_source_sha256 : String :=
  "fa7d18a78275f99fcc493bee58ad4d6d2db7f0d1870c24205e8869d0b446b0ad"

/-- ```
int main(void) {
  long *p;
  { long x = 3; p = &x; }
  return (int)*p;
}
```
`(int)` of a `long` is the identity on the 64-bit value (the probes'
values are small). -/
def p10 : Stmt :=
  .seq (.scope "x" 8                                  -- { long x
    (.seq (.store .i64 (.var "x") (.const 3))         --   = 3;
      (.assign "p" (.var "x"))))                      --   p = &x; }
  (.seq (.load "t" .i64 (.var "p"))                   -- *p
    (.ret (.var "t")))                                -- return (int)...;

theorem probe_p10_every : VerdictEvery fm p10 := by
  show (∃ tr, Behaves (PL fm p10) (start p10) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p10) (start p10) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p10
  apply mu_seq
  apply mu_scope; intro _ _
  apply mu_seq
  apply mu_store; intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  cases hb; cases he
  mu_auto
  apply mu_load; intro p m' v hp hl
  cases hp
  obtain ⟨blk, hb, hal, -⟩ := load_blk_inv hl
  msimp; subst hb; cases hal

/-! ### p09_dead_ptr_toint (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p09_dead_ptr_toint.c`, the C source that the
translation `p09` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p09_source_sha256 : String :=
  "a1e55e5b04825ff14507e76385cda05143170a9a43919a8e06814bfbcc1f03e5"

/-- ```
int main(void) {
  long *p;
  { long x = 0; p = &x; }
  uintptr_t i = (uintptr_t)p;
  return (int)(i & 1);
}
``` -/
def p09 : Stmt :=
  .seq (.scope "x" 8                                  -- { long x
    (.seq (.store .i64 (.var "x") (.const 0))         --   = 0;
      (.assign "p" (.var "x"))))                      --   p = &x; }
  (.seq (.ptrToInt "i" (.var "p"))                    -- uintptr_t i = (uintptr_t)p;
    (.ret (.binop .and (.var "i") (.const 1))))       -- return (int)(i & 1);

theorem probe_p09_every : VerdictEvery fm p09 := by
  show (∃ tr, Behaves (PL fm p09) (start p09) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p09) (start p09) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p09
  apply mu_seq
  apply mu_scope; intro _ _
  apply mu_seq
  apply mu_store; intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  cases hb; cases he
  mu_auto
  apply mu_ptrToInt; intro p m' v hp hl _
  cases hp
  msimp

/-! ### p02_fabricated_int (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p02_fabricated_int.c`, the C source that the
translation `p02` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p02_source_sha256 : String :=
  "4d2ad6289f49a49dc1d3a309bed4b6bd3a6174b3465c50f526ddccd4495b33a9"

/-- ```
int main(void) {
  long *p = (long *)(uintptr_t)0x10;
  return (int)*p;
}
```
`(uintptr_t)0x10` is the integer 16 (an integer-to-integer conversion). -/
def p02 : Stmt :=
  .seq (.intToPtr "p" (.const 0x10))                  -- long *p = (long *)(uintptr_t)0x10;
  (.seq (.load "t" .i64 (.var "p"))                   -- *p
    (.ret (.var "t")))                                -- return (int)...;

theorem probe_p02_every : VerdictEvery fm p02 := by
  show (∃ tr, Behaves (PL fm p02) (start p02) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p02) (start p02) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p02
  apply mu_seq
  apply mu_intToPtr (fun v _ => ⟨_, .none fun _ _ _ h => by cases h.1⟩)
  intro v p hv hi
  cases hv
  cases hi with
  | one h => cases h.1
  | two _hne h => cases h.1
  | none =>
    mu_auto
    apply mu_load; intro p m' v hp hl
    cases hp
    cases hl with
    | mk hr => cases hr

/-! ### p11_null_plus_zero (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p11_null_plus_zero.c`, the C source that the
translation `p11` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p11_source_sha256 : String :=
  "aacd85fe9ae16cdcaf1621ff051318903eee0cf62ea18dd450d09607838b41f1"

/-- ```
int main(void) {
  char *p = 0;
  char *q = p + 0;
  return q == 0;
}
```
The null pointer constant `0` converted to a pointer is the spike's null
pointer `.addr 0`, which is what `intToPtr 0` yields (no object is at
address 0); the comparison `q == 0` compares with that pointer. -/
def p11 : Stmt :=
  .seq (.intToPtr "p" (.const 0))                     -- char *p = 0;
  (.seq (.ptrAdd "q" (.var "p") (.const 0))           -- char *q = p + 0;
  (.seq (.intToPtr "z" (.const 0))                    -- the null pointer constant 0 in q == 0
  (.seq (.ptrEq "r" (.var "q") (.var "z"))            -- q == 0
    (.ret (.var "r")))))                              -- return ...;

theorem probe_p11_every : VerdictEvery fm p11 := by
  show (∃ tr, Behaves (PL fm p11) (start p11) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p11) (start p11) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p11
  apply mu_seq
  apply mu_intToPtr (fun v _ => ⟨_, .none fun _ _ _ h => by cases h.1⟩)
  intro v p hv hi
  cases hv
  cases hi with
  | one h => cases h.1
  | two _hne h => cases h.1
  | none =>
    mu_auto
    apply mu_ptrAdd; intro p n p' hp hn ha
    cases hp
    cases ha

/-! ### p13_uninit_char_use (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p13_uninit_char_use.c`, the C source that the
translation `p13` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p13_source_sha256 : String :=
  "e26a627d4708213e955898841441720e6ae3d570a914acc92fb1f2c665b713ce"

/-- ```
int main(void) {
  unsigned char buf[1];
  unsigned char *p = buf;
  if (p[0] == 0)
    return 1;
  return 2;
}
```
`p[0]` is `*(p + 0)`. -/
def p13 : Stmt :=
  .scope "buf" 1                                      -- unsigned char buf[1];
  (.seq (.assign "p" (.var "buf"))                    -- unsigned char *p = buf;
  (.seq (.ptrAdd "t" (.var "p") (.const 0))           -- p + 0
  (.seq (.load "c" .u8 (.var "t"))                    -- p[0]
  (.seq (.ite (.binop .eq (.var "c") (.const 0))      -- if (p[0] == 0)
      (.ret (.const 1)) .skip)                        --   return 1;
    (.ret (.const 2))))))                             -- return 2;

theorem probe_p13_every : VerdictEvery fm p13 := by
  show (∃ tr, Behaves (PL fm p13) (start p13) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p13) (start p13) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p13
  apply mu_scope; intro _ _
  mu_auto
  apply mu_ptrAdd; intro p n p' hp hn ha
  cases hp; cases hn
  cases ha with
  | blk hb hal h0 h1 =>
  mu_auto
  apply mu_load; intro p m' v hp hl
  cases hp
  obtain ⟨blk, hb, -, -, hd⟩ := load_blk_inv hl
  msimp; subst hb
  cases hd with
  | int hc _ hi => simp [Mem.intBytes, Mem.intByte, Mem.Chunk.size, List.range, List.range.loop] at hi
  | indet _ _ hi =>
    mu_auto
    exact mu_ite_ub (by simp [evalCond, evalExpr, Locals.set])

/-! ### p14_uninit_long_use (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p14_uninit_long_use.c`, the C source that the
translation `p14` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p14_source_sha256 : String :=
  "df7a1d0dce1815bdd8d78e2708e50ffed289972f820d99e0e0b34d0984fe495e"

/-- ```
int main(void) {
  long buf[1];
  long *p = buf;
  return (int)(p[0] + 1);
}
``` -/
def p14 : Stmt :=
  .scope "buf" 8                                      -- long buf[1];
  (.seq (.assign "p" (.var "buf"))                    -- long *p = buf;
  (.seq (.ptrAdd "t" (.var "p") (.const 0))           -- p + 0
  (.seq (.load "v" .i64 (.var "t"))                   -- p[0]
    (.ret (.binop .add (.var "v") (.const 1))))))     -- return (int)(p[0] + 1);

theorem probe_p14_every : VerdictEvery fm p14 := by
  show (∃ tr, Behaves (PL fm p14) (start p14) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p14) (start p14) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p14
  apply mu_scope; intro _ _
  mu_auto
  apply mu_ptrAdd; intro p n p' hp hn ha
  cases hp; cases hn
  cases ha with
  | blk hb hal h0 h1 =>
  mu_auto
  apply mu_load; intro p m' v hp hl
  cases hp
  obtain ⟨blk, hb, -, -, hd⟩ := load_blk_inv hl
  msimp; subst hb
  cases hd with
  | int hc _ hi => simp [Mem.intBytes, Mem.intByte, Mem.Chunk.size, List.range, List.range.loop] at hi
  | indet _ _ hi =>
    mu_auto
    exact mu_ret_ub (by simp [evalExpr, Locals.set])

/-! ### p07_dead_ptr_eq (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p07_dead_ptr_eq.c`, the C source that the
translation `p07` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p07_source_sha256 : String :=
  "d0aff089aca3da1b751af9098dec20a722ecb04503af4443aaf5be3952bef1c4"

/-- ```
int main(void) {
  long *p;
  { long x = 0; p = &x; }
  long y = 0;
  return p == &y;
}
``` -/
def p07 : Stmt :=
  .seq (.scope "x" 8                                  -- { long x
    (.seq (.store .i64 (.var "x") (.const 0))         --   = 0;
      (.assign "p" (.var "x"))))                      --   p = &x; }
  (.scope "y" 8                                       -- long y
    (.seq (.store .i64 (.var "y") (.const 0))         --   = 0;
    (.seq (.ptrEq "r" (.var "p") (.var "y"))          -- p == &y
      (.ret (.var "r")))))                            -- return ...;

theorem probe_p07_every : VerdictEvery fm p07 := by
  show (∃ tr, Behaves (PL fm p07) (start p07) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p07) (start p07) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p07
  apply mu_seq
  apply mu_scope; intro _ _
  apply mu_seq
  apply mu_store; intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  cases hb; cases he
  mu_auto
  apply mu_scope; intro _ _
  apply mu_seq
  apply mu_store; intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  msimp; subst hb; subst he
  mu_auto
  apply mu_ptrEq; intro p q r hp hq hr
  cases hp; cases hq
  cases hr with
  | known hl => msimp
  | unknownNe hl => msimp
  | unknownMay hl => msimp

/-! ### p12_uninit_char_copy (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p12_uninit_char_copy.c`, the C source that the
translation `p12` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p12_source_sha256 : String :=
  "697f7e420e9891d8188919849e2ecf739d948adeab33a907534b6abd9bbdf3ce"

/-- ```
int main(void) {
  unsigned char buf[2];
  unsigned char *p = buf;
  p[1] = p[0];
  return 0;
}
``` -/
def p12 : Stmt :=
  .scope "buf" 2                                      -- unsigned char buf[2];
  (.seq (.assign "p" (.var "buf"))                    -- unsigned char *p = buf;
  (.seq (.ptrAdd "s" (.var "p") (.const 0))           -- p + 0
  (.seq (.load "c" .u8 (.var "s"))                    -- p[0]
  (.seq (.ptrAdd "d" (.var "p") (.const 1))           -- p + 1
  (.seq (.store .u8 (.var "d") (.var "c"))            -- p[1] = p[0];
    (.ret (.const 0)))))))                            -- return 0;

theorem p12_noUB : NoUB (PL fm p12) (RetsIn [0]) (start p12) := by
  unfold start p12
  apply nu_scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
  nu_auto
  apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
  intro p n p' hp hn ha
  cases hp; cases hn
  cases ha with
  | blk hb hal h0 h1 =>
  nu_auto
  apply nu_load ⟨_, _, _, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl
    (.indet (by intro h; cases h) (.other (fun _ _ h => by cases h) .nil) rfl)⟩
  intro p m' v hp hl
  cases hp
  obtain ⟨blk, hb, -, -, hd⟩ := load_blk_inv hl
  msimp; subst hb
  cases hd with
  | int hc _ hi => simp [Mem.intBytes, Mem.intByte, Mem.Chunk.size, List.range, List.range.loop] at hi
  | indet _ hx hi =>
    cases hx with
    | other _ hx =>
    cases hx
    nu_auto
    apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
    intro p n p' hp hn ha
    cases hp; cases hn
    cases ha with
    | blk hb hal h0 h1 =>
    nu_auto
    apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl⟩
    intro p v m' hp hv hs
    nu_auto
    exact noUB_ret _ _ _ _ _ _ 0 rfl (retsIn_of_mem (by decide))

theorem probe_p12_none : VerdictNone fm p12 0 [] := by
  show (Behaves (PL fm p12) (start p12) (.term [.retOut 0]) ∧ Safe (PL fm p12) (start p12)) ∧
      ∀ tr, Behaves (PL fm p12) (start p12) (.term tr) → ∃ w ∈ [0], tr = [.retOut w]
  refine ⟨⟨?_, (p12_noUB fm).safe⟩, fun _ hb => (p12_noUB fm).term hb⟩
  apply term_of_ret
  · unfold start p12
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.indet (by intro h; cases h) (.other (fun _ _ h => by cases h) .nil) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    exact .refl _
  · rfl
  · all_dead

/-! ### p15_word_copy_partial (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p15_word_copy_partial.c`, the C source that the
translation `p15` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p15_source_sha256 : String :=
  "26aa69afd278c78f3246f41dae2f90590a1d287138ad7eefcce46472965f86ea"

/-- ```
int main(void) {
  long a[2];
  unsigned char *c = (unsigned char *)a;
  c[0] = 42;
  a[1] = a[0];
  return ((unsigned char *)&a[1])[0];
}
```
Pointer casts between object types are the identity on spike pointers
(which are untyped). Array indexing `a[i]` is `*(a + i)`, the spike's
`ptrAdd` taking the byte offset `8 * i` for a `long` element. The
`unsigned char` result, converted to `int`, is the loaded byte. -/
def p15 : Stmt :=
  .scope "a" 16                                       -- long a[2];
  (.seq (.assign "c" (.var "a"))                      -- unsigned char *c = (unsigned char *)a;
  (.seq (.ptrAdd "t" (.var "c") (.const 0))           -- c + 0
  (.seq (.store .u8 (.var "t") (.const 42))           -- c[0] = 42;
  (.seq (.ptrAdd "s" (.var "a") (.const 0))           -- a + 0
  (.seq (.load "w" .i64 (.var "s"))                   -- a[0]
  (.seq (.ptrAdd "d" (.var "a") (.const 8))           -- a + 1
  (.seq (.store .i64 (.var "d") (.var "w"))           -- a[1] = a[0];
  (.seq (.ptrAdd "e" (.var "a") (.const 8))           -- &a[1], cast to unsigned char *
  (.seq (.ptrAdd "f" (.var "e") (.const 0))           -- ... + 0
  (.seq (.load "r" .u8 (.var "f"))                    -- ((unsigned char *)&a[1])[0]
    (.ret (.var "r"))))))))))))                       -- return ...;

theorem p15_noUB : NoUB (PL fm p15) (RetsIn [42]) (start p15) := by
  unfold start p15
  apply nu_scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
  nu_auto
  apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
  intro p n p' hp hn ha
  cases hp; cases hn
  cases ha with
  | blk hb hal h0 h1 =>
  nu_auto
  apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl⟩
  intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  msimp; subst hb; subst he
  nu_auto
  apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
  intro p n p' hp hn ha
  cases hp; cases hn
  cases ha with
  | blk hb hal h0 h1 =>
  nu_auto
  apply nu_load ⟨_, _, _, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl
    (.indet (by intro h; cases h) (Examples.exposeFrags_noFrag (by decide)) (by decide))⟩
  intro p m' v hp hl
  cases hp
  obtain ⟨blk, hb, -, -, hd⟩ := load_blk_inv hl
  msimp; subst hb
  cases hd with
  | int hc hx hi => simp [Mem.intBytes, Mem.intByte, Mem.Chunk.size, List.range, List.range.loop] at hi
  | indet _ hx hi =>
    have := exposeFrags_noFrag_inv hx (by decide)
    subst this
    nu_auto
    apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
    intro p n p' hp hn ha
    cases hp; cases hn
    cases ha with
    | blk hb hal h0 h1 =>
    nu_auto
    apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl⟩
    intro p v m' hp hv hs
    cases hp; cases hv
    obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
    msimp; subst hb; subst he
    nu_auto
    apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
    intro p n p' hp hn ha
    cases hp; cases hn
    cases ha with
    | blk hb hal h0 h1 =>
    nu_auto
    apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
    intro p n p' hp hn ha
    cases hp; cases hn
    cases ha with
    | blk hb hal h0 h1 =>
    nu_auto
    apply nu_load ⟨_, _, _, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.int (by decide) (Examples.exposeFrags_noFrag (by decide)) rfl)⟩
    intro p m' v hp hl
    cases hp
    obtain ⟨blk, hb, -, -, hd⟩ := load_blk_inv hl
    msimp; subst hb
    cases hd with
    | int hc hx hi =>
      nu_auto
      exact noUB_ret _ _ _ _ _ _ _ rfl (retsIn_of_mem (by simp [Mem.intBytes, Mem.intByte, Mem.intAByte, List.range, List.range.loop] at hi; subst hi; decide))
    | indet _ hx hi =>
      have := exposeFrags_noFrag_inv hx (by decide)
      subst this
      simp [Mem.intBytes, Mem.intByte, Mem.intAByte, List.range, List.range.loop] at hi

theorem probe_p15_none : VerdictNone fm p15 42 [] := by
  show (Behaves (PL fm p15) (start p15) (.term [.retOut 42]) ∧ Safe (PL fm p15) (start p15)) ∧
      ∀ tr, Behaves (PL fm p15) (start p15) (.term tr) → ∃ w ∈ [42], tr = [.retOut w]
  refine ⟨⟨?_, (p15_noUB fm).safe⟩, fun _ hb => (p15_noUB fm).term hb⟩
  apply term_of_ret
  · unfold start p15
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.indet (by intro h; cases h) (Examples.exposeFrags_noFrag (by decide)) (by decide)))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.int (by decide) (Examples.exposeFrags_noFrag (by decide)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    exact .refl _
  · simp [evalExpr, Locals.set, Bridge.ofBytes_single]
  · all_dead

/-! ### p17_onepast_eq_char (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p17_onepast_eq_char.c`, the C source that the
translation `p17` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p17_source_sha256 : String :=
  "c92f1f6a094ef1491d69bb6eebe7ac7391965f680b501228f3d0914d058800b0"

/-- ```
int main(void) {
  char x = 0, y = 0;
  return (&x + 1 == &y) || (&y + 1 == &x);
}
```
`char` objects are 1-byte blocks, initialised by `u8` stores. `||`
evaluates its right operand only if the left one is `0`, and yields `1` or
the right operand's value (a comparison, so `0` or `1`). -/
def p17 : Stmt :=
  .scope "x" 1                                        -- char x
  (.seq (.store .u8 (.var "x") (.const 0))            --   = 0,
  (.scope "y" 1                                       --   y
  (.seq (.store .u8 (.var "y") (.const 0))            --   = 0;
  (.seq (.ptrAdd "a" (.var "x") (.const 1))           -- &x + 1
  (.seq (.ptrEq "r" (.var "a") (.var "y"))            -- &x + 1 == &y
  (.seq (.ite (.var "r")                              -- ... ||
      (.assign "o" (.const 1))                        --   1, if the left operand is nonzero
      (.seq (.ptrAdd "b" (.var "y") (.const 1))       --   &y + 1
        (.ptrEq "o" (.var "b") (.var "x"))))          --   &y + 1 == &x
    (.ret (.var "o"))))))))                           -- return ...;

theorem p17_noUB : NoUB (PL fm p17) (RetsIn [0]) (start p17) := by
  unfold start p17
  apply nu_scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
  apply nu_seq
  apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl⟩
  intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  msimp; subst hb; subst he
  nu_auto
  apply nu_scope (by decide) ⟨fun b => if b = 0 then 8 else 16, Examples.consistent_of rfl (by place) (by place)⟩
  apply nu_seq
  apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl⟩
  intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  msimp; subst hb; subst he
  nu_auto
  apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
  intro p n p' hp hn ha
  cases hp; cases hn
  cases ha with
  | blk hb hal h0 h1 =>
  nu_auto
  refine nu_ptrEq ?_ ?_
  · refine (ptrEq_exists_unknown (p := .blk 0 1) (q := .blk 1 0) ?_ ?_ ?_ ?_).elim
      fun r hr => ⟨.blk 0 1, .blk 1 0, r, rfl, rfl, hr⟩
    · msimp
    · msimp
    · intro _ _ _ h; obtain ⟨h1, h2⟩ := h; cases h1; cases h2
    · msimp
  intro p q r hp hq hr
  cases hp; cases hq
  obtain rfl := ptrEq_mod_false (by decide) rfl rfl rfl (by decide) hr
  nu_auto
  apply nu_ite (b := false) rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    nu_auto
    apply nu_ptrAdd ⟨_, _, _, rfl, rfl, .blk rfl rfl (by decide) (by decide)⟩
    intro p n p' hp hn ha
    cases hp; cases hn
    cases ha with
    | blk hb hal h0 h1 =>
    nu_auto
    refine nu_ptrEq ?_ ?_
    · refine (ptrEq_exists_unknown (p := .blk 1 1) (q := .blk 0 0) ?_ ?_ ?_ ?_).elim
        fun r hr => ⟨.blk 1 1, .blk 0 0, r, rfl, rfl, hr⟩
      · msimp
      · msimp
      · intro _ _ _ h; obtain ⟨h1, h2⟩ := h; cases h1; cases h2
      · msimp
    intro p q r hp hq hr
    cases hp; cases hq
    obtain rfl := ptrEq_mod_false (by decide) rfl rfl rfl (by decide) hr
    nu_auto
    exact noUB_ret _ _ _ _ _ _ _ rfl (retsIn_of_mem (by decide))

theorem probe_p17_none : VerdictNone fm p17 0 [] := by
  show (Behaves (PL fm p17) (start p17) (.term [.retOut 0]) ∧ Safe (PL fm p17) (start p17)) ∧
      ∀ tr, Behaves (PL fm p17) (start p17) (.term tr) → ∃ w ∈ [0], tr = [.retOut w]
  refine ⟨⟨?_, (p17_noUB fm).safe⟩, fun _ hb => (p17_noUB fm).term hb⟩
  apply term_of_ret
  · unfold start p17
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.scope (by decide)
      ⟨fun b => if b = 0 then 8 else 16, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrEq (p := .blk 0 1) (q := .blk 1 0) rfl rfl
      (.unknownNe (by msimp) (by msimp) (fun _ _ _ h => by obtain ⟨h1, h2⟩ := h; cases h1; cases h2) (by msimp)
        (not_mayAlias_mod rfl rfl (by decide)))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.iteF rfl) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.ptrEq (p := .blk 1 1) (q := .blk 0 0) rfl rfl
      (.unknownNe (by msimp) (by msimp) (fun _ _ _ h => by obtain ⟨h1, h2⟩ := h; cases h1; cases h2) (by msimp)
        (not_mayAlias_mod rfl rfl (by decide)))) ?_
    refine Examples.Star.silent .skipSeq ?_
    exact .refl _
  · rfl
  · all_dead

/-! ### p01_roundtrip_exposed (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p01_roundtrip_exposed.c`, the C source that the
translation `p01` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p01_source_sha256 : String :=
  "cc5540e901485a545830a0dafe6bbd9567ee3abacc0c22a71c4242e7638430be"

/-- ```
int main(void) {
  long x = 1;
  uintptr_t i = (uintptr_t)&x;
  long *p = (long *)i;
  *p = 2;
  return (int)x;
}
``` -/
def p01 : Stmt :=
  .scope "x" 8                                        -- long x
  (.seq (.store .i64 (.var "x") (.const 1))           --   = 1;
  (.seq (.ptrToInt "i" (.var "x"))                    -- uintptr_t i = (uintptr_t)&x;
  (.seq (.intToPtr "p" (.var "i"))                    -- long *p = (long *)i;
  (.seq (.store .i64 (.var "p") (.const 2))           -- *p = 2;
  (.seq (.load "t" .i64 (.var "x"))                   -- x
    (.ret (.var "t")))))))                            -- return (int)x;

theorem p01_noUB : NoUB (PL fm p01) (RetsIn [2]) (start p01) := by
  unfold start p01
  apply nu_scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
  apply nu_seq
  apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl⟩
  intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  msimp; subst hb; subst he
  nu_auto
  refine nu_ptrToInt_blk (pl := fun _ => 8) (Examples.consistent_of rfl (by place) (by place)) rfl rfl rfl rfl
    (by decide) ?_
  intro m' v ht
  obtain ⟨blk, a, m₁, blk₁, hb, hoff, hr, hb₁, rfl, rfl⟩ := ptrToInt_blk_inv ht
  obtain ⟨blk', hb', hal', ⟨ha, rfl⟩ | ⟨ha, hv, rfl⟩⟩ := reveal_inv hr
  · msimp; subst hb'; cases ha
  obtain ⟨h8, hpos, hlt, -, -⟩ := hv
  msimp; subst hb'; subst hb; subst hb₁
  simp [blockAlign] at h8 hlt
  clear hs hr hal' ha hoff
  have hv : (BitVec.ofNat 64 a).toNat = a := by simp; omega
  nu_auto
  apply nu_intToPtr rfl
  intro p hi
  cases hi with
  | none h => exfalso; apply h 0 _ a; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hv]
  | two _hne hc₁ hc₂ he₁ he₂ =>
    obtain ⟨hb₁, -, -, ha₁, -, -⟩ := hc₁
    obtain ⟨hb₂, -, -, ha₂, -, -⟩ := hc₂
    msimp
    obtain ⟨rfl, rfl⟩ := hb₁
    obtain ⟨rfl, rfl⟩ := hb₂
    simp at ha₁ ha₂ he₁
    omega
  | one hc hu =>
    obtain ⟨hb₁, -, -, ha₁, -, -⟩ := hc
    msimp
    obtain ⟨rfl, rfl⟩ := hb₁
    simp at ha₁
    subst ha₁
    have hm : a % 2 ^ 64 = a := Nat.mod_eq_of_lt hv
    simp only [hm, Nat.sub_self]
    clear hu ht
    nu_auto
    apply nu_store ⟨_, _, _, rfl, rfl, .mk (.blk rfl rfl (by simp [Mem.Chunk.size]) (by simp [Mem.Chunk.size])) rfl rfl⟩
    intro p v m' hp hv hs
    cases hp; cases hv
    obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
    msimp; subst hb; subst he
    clear hs
    nu_auto
    apply nu_load ⟨_, _, _, rfl, .mk (.blk rfl rfl (by simp [Mem.Chunk.size]) (by simp [Mem.Chunk.size])) rfl
      (.int (by decide) (Examples.exposeFrags_noFrag (by simp [Mem.getBytes, Examples.isFrag, List.range,
        List.range.loop, Mem.bytesOf, Mem.Chunk.size])) rfl)⟩
    intro p m' v hp hl
    cases hp
    obtain ⟨blk, hb, -, -, hd⟩ := load_blk_inv hl
    msimp; subst hb
    cases hd with
    | int hc hx hi =>
      nu_auto
      exact noUB_ret _ _ _ _ _ _ _ rfl (retsIn_of_mem (by simp [Mem.intBytes, Mem.intByte, Mem.intAByte, List.range, List.range.loop, Mem.bytesOf] at hi; subst hi; decide))
    | indet _ hx hi =>
      have := exposeFrags_noFrag_inv hx (by simp [Examples.isFrag, List.range, List.range.loop, Mem.bytesOf])
      subst this
      simp [Mem.intBytes, Mem.intByte, Mem.intAByte, List.range, List.range.loop, Mem.bytesOf] at hi

theorem probe_p01_none : VerdictNone fm p01 2 [] := by
  show (Behaves (PL fm p01) (start p01) (.term [.retOut 2]) ∧ Safe (PL fm p01) (start p01)) ∧
      ∀ tr, Behaves (PL fm p01) (start p01) (.term tr) → ∃ w ∈ [2], tr = [.retOut w]
  refine ⟨⟨?_, (p01_noUB fm).safe⟩, fun _ hb => (p01_noUB fm).term hb⟩
  apply term_of_ret
  · unfold start p01
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 0 0) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 8) rfl (by decide) (.mk (.fresh rfl rfl rfl (Examples.validAddr_of (fun b' blk' hne hb => by
        have hne' : b' ≠ 0 := hne; msimp; simp [hne'] at hb) (by decide) (by decide) (by decide)
        (fun _ => 8) (Examples.consistent_of rfl (by place) (by place)) rfl)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.intToPtr rfl (.one (b := 0) (a := 8) ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
      fun b' blk' a' hc => by obtain ⟨hb, -⟩ := hc; msimp; exact hb.1)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.int (by decide) (Examples.exposeFrags_noFrag (by decide)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    exact .refl _
  · simp [evalExpr, Locals.set]; decide
  · all_dead

/-! ### p19_unexposed_guess (verdict `every`) -/

/-- The SHA-256 of `tests/cerberus/p19_unexposed_guess.c`, the C source that the
translation `p19` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p19_source_sha256 : String :=
  "36e75b12c26b2f87bde93d13c0f1c38c4efe06729a14a5729c3016b9252eec95"

/-- No exposed live block of p19's memory, after `x` (block 0) is revealed
at `a` and exposed, contains `a - 8`: `x` starts at `a`, and `y` (block 1)
is not exposed. -/
local macro "p19_cand " hc:ident : tactic => `(tactic| (
  obtain ⟨hb, -, hex, ha', h1, h2⟩ := $hc
  msimp
  split at hb
  · cases hb; simp at ha' hex; subst ha'; simp [BinOp.eval, BitVec.toNat_sub] at h1; omega
  · split at hb
    · cases hb; simp at hex
    · cases hb))

/-- ```
int main(void) {
  long x = 1, y = 2;
  uintptr_t ux = (uintptr_t)&x;
  long *p = (long *)(ux - sizeof(long));
  *p = 5;
  return (int)y;
}
```
`sizeof(long)` is 8. -/
def p19 : Stmt :=
  .scope "x" 8                                        -- long x
  (.seq (.store .i64 (.var "x") (.const 1))           --   = 1,
  (.scope "y" 8                                       --   y
  (.seq (.store .i64 (.var "y") (.const 2))           --   = 2;
  (.seq (.ptrToInt "ux" (.var "x"))                   -- uintptr_t ux = (uintptr_t)&x;
  (.seq (.intToPtr "p" (.binop .sub (.var "ux") (.const 8)))  -- long *p = (long *)(ux - sizeof(long));
  (.seq (.store .i64 (.var "p") (.const 5))           -- *p = 5;
  (.seq (.load "t" .i64 (.var "y"))                   -- y
    (.ret (.var "t")))))))))                          -- return (int)y;

theorem probe_p19_every : VerdictEvery fm p19 := by
  show (∃ tr, Behaves (PL fm p19) (start p19) (.ub tr)) ∧
      ∀ b, Behaves (PL fm p19) (start p19) b → ∃ tr, b = .ub tr
  refine everyUB ?_
  unfold start p19
  apply mu_scope; intro _ _
  apply mu_seq
  apply mu_store; intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  msimp; subst hb; subst he
  mu_auto
  apply mu_scope; intro _ _
  apply mu_seq
  apply mu_store; intro p v m' hp hv hs
  cases hp; cases hv
  obtain ⟨blk, bs, hb, -, -, he, rfl⟩ := store_blk_inv hs
  msimp; subst hb; subst he
  clear hs
  mu_auto
  apply mu_ptrToInt; intro p m' v hp hl ht
  cases hp
  obtain ⟨blk, a, m₁, blk₁, hb, hoff, hr, hb₁, rfl, rfl⟩ := ptrToInt_blk_inv ht
  obtain ⟨blk', hb', hal', ⟨ha, rfl⟩ | ⟨ha, hv, rfl⟩⟩ := reveal_inv hr
  · msimp; subst hb'; cases ha
  obtain ⟨h8, hpos, hlt, -, -⟩ := hv
  msimp; subst hb'; subst hb; subst hb₁
  simp [blockAlign] at h8 hlt
  clear hr hal' ha hoff ht hl
  have hv : (BitVec.ofNat 64 a - 8).toNat = a - 8 := by
    simp [BitVec.toNat_sub]; omega
  mu_auto
  refine mu_intToPtr ?_ ?_
  · intro v hv'
    simp [evalInt, evalExpr, Locals.set] at hv'
    subst hv'
    refine ⟨_, .none fun b blk a' hc => ?_⟩
    p19_cand hc
  · intro v p hv' hi
    simp [evalInt, evalExpr, Locals.set] at hv'
    subst hv'
    cases hi with
    | none =>
      mu_auto
      apply mu_store; intro p v m' hp hv hs
      cases hp
      cases hs with
      | mk hr => simp [Mem.norm] at hr; cases hr
    | one hc => p19_cand hc
    | two _hne hc => p19_cand hc

/-! ### The adjacency test of p03, p04 and p06 -/

/-- The common start of p03, p04 and p06:
```
  long x = 0, y = 0;
  long *lo, *hi;
  if ((uintptr_t)(&x + 1) == (uintptr_t)&y) { lo = &x; hi = &y; }
  else if ((uintptr_t)(&y + 1) == (uintptr_t)&x) { lo = &y; hi = &x; }
  else return 0;
```
`&x + 1` is a byte offset of 8 (one `long`). The operands of `==` are
evaluated left to right (their order is unspecified in C, and neither has
side effects other than exposure). -/
def addrTest : Stmt :=
  .seq (.ptrAdd "t1" (.var "x") (.const 8))           -- &x + 1
  (.seq (.ptrToInt "u1" (.var "t1"))                  -- (uintptr_t)(&x + 1)
  (.seq (.ptrToInt "u2" (.var "y"))                   -- (uintptr_t)&y
  (.ite (.binop .eq (.var "u1") (.var "u2"))          -- if (... == ...)
    (.seq (.assign "lo" (.var "x"))                   --   { lo = &x;
      (.assign "hi" (.var "y")))                      --     hi = &y; }
    (.seq (.ptrAdd "t2" (.var "y") (.const 8))        -- else if: &y + 1
    (.seq (.ptrToInt "u3" (.var "t2"))                --   (uintptr_t)(&y + 1)
    (.seq (.ptrToInt "u4" (.var "x"))                 --   (uintptr_t)&x
    (.ite (.binop .eq (.var "u3") (.var "u4"))        --   (... == ...)
      (.seq (.assign "lo" (.var "y"))                 --   { lo = &y;
        (.assign "hi" (.var "x")))                    --     hi = &x; }
      (.ret (.const 0)))))))))                        -- else return 0;

/-- `int main(void) { long x = 0, y = 0; long *lo, *hi; <addrTest> <rest> }` -/
def twoLongs (rest : Stmt) : Stmt :=
  .scope "x" 8                                        -- long x
  (.seq (.store .i64 (.var "x") (.const 0))           --   = 0,
  (.scope "y" 8                                       --   y
  (.seq (.store .i64 (.var "y") (.const 0))           --   = 0;
  (.seq addrTest rest))))

/-! ### p04_onepast_amb_conflict (verdict `some`) -/

/-- The SHA-256 of `tests/cerberus/p04_onepast_amb_conflict.c`, the C source that the
translation `p04` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p04_source_sha256 : String :=
  "94ef631cad6c8e8eaec8eafabacec5e8fc6f207592e049a1ccc5f53cd2cfbcb0"

/-- ```
int main(void) {
  <twoLongs and addrTest>
  (void)hi;
  uintptr_t u = (uintptr_t)(lo + 1);
  long *p = (long *)u;
  long *q = p;
  *p = 11;
  long *r = q - 1;
  return (int)*r;
}
``` -/
def p04 : Stmt := twoLongs
  (.seq (.assign "_" (.var "hi"))                     -- (void)hi;
  (.seq (.ptrAdd "t3" (.var "lo") (.const 8))         -- lo + 1
  (.seq (.ptrToInt "u" (.var "t3"))                   -- uintptr_t u = (uintptr_t)(lo + 1);
  (.seq (.intToPtr "p" (.var "u"))                    -- long *p = (long *)u;
  (.seq (.assign "q" (.var "p"))                      -- long *q = p;
  (.seq (.store .i64 (.var "p") (.const 11))          -- *p = 11;
  (.seq (.ptrAdd "r" (.var "q") (.const (-8)))        -- long *r = q - 1;
  (.seq (.load "v" .i64 (.var "r"))                   -- *r
    (.ret (.var "v"))))))))))                         -- return (int)*r;

attribute [local simp] plXY

set_option maxHeartbeats 1000000 in
/-- `x` at 8 and `y` at 32: the adjacency test fails both ways, and the
program returns 0. -/
theorem addrTest_apart (rest : Stmt) :
    Behaves (PL fm (twoLongs rest)) (start (twoLongs rest)) (.term [.retOut 0]) := by
  apply term_of_ret (k := .seq rest (.endScope 1 (.endScope 0 .stop)))
  · unfold start twoLongs addrTest
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.scope (by decide) ⟨plXY 32, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 0 8) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 8) rfl (by decide) (.mk (.fresh rfl rfl rfl (Examples.validAddr_of (fun b' blk' hne hb => by
        have hne' : b' ≠ 0 := hne; msimp; split at hb <;> (try (cases hb; rfl)) <;> simp_all) (by decide) (by decide)
        (by decide) (plXY 32) (Examples.consistent_of rfl (by place) (by place)) rfl)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 1 0) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 32) rfl (by decide) (.mk (.fresh rfl rfl rfl ⟨by decide, by decide, by decide,
        fun b' blk' a' hne hb ha _ => by
          have hne' : b' ≠ 1 := hne
          by_cases h0 : b' = 0
          · subst h0; msimp_at hb; subst hb; simp at ha; subst ha; decide
          · msimp_at hb; simp [h0, hne'] at hb,
        plXY 32, Examples.consistent_of rfl (by place) (by place), rfl⟩) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.iteF rfl) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 1 8) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 32) rfl (by decide) (.mk (.known rfl rfl rfl) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 0 0) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 8) rfl (by decide) (.mk (.known rfl rfl rfl) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.iteF rfl) ?_
    exact .refl _
  · rfl
  · all_dead

set_option maxHeartbeats 1000000 in
theorem probe_p04_some : VerdictSome fm p04 0 := by
  show (∃ tr, Behaves (PL fm p04) (start p04) (.ub tr)) ∧
      Behaves (PL fm p04) (start p04) (.term [.retOut 0])
  constructor
  · -- `x` at 8, `y` at 16: adjacent, and `q - 1` is UB.
    refine ⟨[], .ub (s' := .wrong) ?_ (by simp [PL, lts])⟩
    unfold start p04 twoLongs addrTest
    adj_prefix
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 0 8) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 8) rfl (by decide) (.mk (.known rfl rfl rfl) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.intToPtr rfl (.two (b₁ := 0) (b₂ := 1) (a₁ := 8) (a₂ := 16) (by decide)
      ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.amb rfl rfl (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.memUB ?_) (.refl _)
    intro p n hp hn ⟨p', ha⟩
    cases hp; cases hn
    simp [Mem.norm, Mem.commit, Mem.update, Mem.bumpAmb] at ha
    cases ha with
    | blk _ _ h0 => exact absurd h0 (by decide)
  · -- `x` at 8, `y` at 32: not adjacent, and the program returns 0.
    exact addrTest_apart fm _

end Probes

section Probes

variable (fm : FloatModel)

attribute [local simp] plXY

/-! ### p03_onepast_amb_deref (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p03_onepast_amb_deref.c`, the C source that the
translation `p03` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p03_source_sha256 : String :=
  "994cbe051114cf9b9c2b478d6c26aac0ecdedec3d1fc7042e838a5f5761c4172"

/-- The rest of p03, after the adjacency test:
```
  uintptr_t u = (uintptr_t)(lo + 1);
  long *p = (long *)u;
  *p = 11;
  return (int)*hi;
}
``` -/
def rest03 : Stmt :=
  .seq (.ptrAdd "t3" (.var "lo") (.const 8))          -- lo + 1
  (.seq (.ptrToInt "u" (.var "t3"))                   -- uintptr_t u = (uintptr_t)(lo + 1);
  (.seq (.intToPtr "p" (.var "u"))                    -- long *p = (long *)u;
  (.seq (.store .i64 (.var "p") (.const 11))          -- *p = 11;
  (.seq (.load "v" .i64 (.var "hi"))                  -- *hi
    (.ret (.var "v"))))))                             -- return (int)*hi;

/-- p03: `twoLongs` with `rest03`. -/
def p03 : Stmt := twoLongs rest03

/-- Two live, exposed, revealed 8-byte objects, `lo` at `al` and `hi`
right after it, and no other object; no ambiguity resolved yet. -/
structure Adj (m : Mem) (lo hi : BlockId) (al : Nat) : Prop where
  ne : lo ≠ hi
  lo_blk : ∃ L, m.blocks lo = some L ∧ L.size = 8 ∧ L.alive ∧ L.exposed ∧ L.addr = some al
  hi_blk : ∃ H, m.blocks hi = some H ∧ H.size = 8 ∧ H.alive ∧ H.exposed ∧ H.addr = some (al + 8)
  others : ∀ b, b ≠ lo → b ≠ hi → m.blocks b = none
  amb : m.ambChoice m.ambNext = none
  bound : al + 16 < 2 ^ 64

/-- In `Adj`, the integer one past the end of `lo` is in exactly `lo` (one
past its end) and `hi` (its start). -/
theorem Adj.cand {m : Mem} {lo hi : BlockId} {al : Nat} (h : Adj m lo hi al) {b : BlockId} {B : Block} {a : Nat}
    (hc : Mem.Cand m (al + 8) b B a) : (b = lo ∧ a = al ∧ B.size = 8) ∨ (b = hi ∧ a = al + 8 ∧ B.size = 8) := by
  obtain ⟨hb, -, -, ha, -, -⟩ := hc
  obtain ⟨L, hL, hLs, -, -, hLa⟩ := h.lo_blk
  obtain ⟨H, hH, hHs, -, -, hHa⟩ := h.hi_blk
  by_cases h1 : b = lo
  · subst h1; rw [hL] at hb; cases hb; rw [hLa] at ha; cases ha; exact .inl ⟨rfl, rfl, hLs⟩
  by_cases h2 : b = hi
  · subst h2; rw [hH] at hb; cases hb; rw [hHa] at ha; cases ha; exact .inr ⟨rfl, rfl, hHs⟩
  rw [h.others b h1 h2] at hb; cases hb

theorem p03_rest {body : Stmt} {R : List Event → Prop} {m : Mem} {lo hi : BlockId} {al : Nat} {env : Locals} {k : Cont} (hw : m.WF) (h : Adj m lo hi al)
    (hlo : env "lo" = .ptr (.blk lo 0)) (hhi : env "hi" = .ptr (.blk hi 0)) (hR : R [.retOut 11]) :
    NoUB (PL fm body) R (.run rest03 k env [] m) := by
  obtain ⟨L, hL, hLs, hLa, hLe, hLad⟩ := h.lo_blk
  unfold rest03
  apply nu_seq
  refine nu_ptrAdd_blk (off := 0) (by simp [evalPtr, evalExpr, hlo]) rfl hL hLa (by decide) (by simp [hLs]) ?_
  apply nu_skipSeq; apply nu_seq
  refine nu_ptrToInt_known (off := 8) hw (by simp [evalPtr, evalExpr, Locals.set]) hL hLa hLad (by simp [hLs]) ?_
  intro hw₁
  have hbd := h.bound
  have hv : (BitVec.ofNat 64 (al + 8)).toNat = al + 8 := by simp; omega
  -- The memory after the conversion: `lo` exposed again (it already was).
  have h₁ : Adj (m.update lo { L with exposed := true }) lo hi al := by
    obtain ⟨H, hH, hHs, hHa, hHe, hHad⟩ := h.hi_blk
    refine ⟨h.ne, ⟨_, Bridge.update_self _ _ _, hLs, hLa, rfl, hLad⟩,
      ⟨H, by rw [Bridge.update_ne _ _ (Ne.symm h.ne)]; exact hH, hHs, hHa, hHe, hHad⟩,
      fun b h1 h2 => by rw [Bridge.update_ne _ _ h1]; exact h.others b h1 h2, h.amb, hbd⟩
  generalize m.update lo { L with exposed := true } = m₁ at h₁ hw₁ ⊢
  clear hL hLs hLa hLe hLad L
  nu_auto
  refine nu_intToPtr rfl fun p hit => ?_
  obtain ⟨L, hL, hLs, hLa, hLe, hLad⟩ := h₁.lo_blk
  obtain ⟨H, hH, hHs, hHa, hHe, hHad⟩ := h₁.hi_blk
  have hlc : Mem.Cand m₁ (BitVec.ofNat 64 (al + 8)).toNat lo L al :=
    ⟨hL, hLa, hLe, hLad, by omega, by omega⟩
  have hhc : Mem.Cand m₁ (BitVec.ofNat 64 (al + 8)).toNat hi H (al + 8) :=
    ⟨hH, hHa, hHe, hHad, by omega, by omega⟩
  cases hit with
  | none hn => exact absurd hlc (hn _ _ _)
  | one _ hu => exact absurd ((hu _ _ _ hlc).trans (hu _ _ _ hhc).symm) h₁.ne
  | two _hne hc₁ hc₂ he₁ he₂ =>
    rw [hv] at hc₁ hc₂ he₁ he₂
    rcases h₁.cand hc₁ with ⟨rfl, rfl, hs₁⟩ | ⟨rfl, rfl, hs₁⟩ <;>
    rcases h₁.cand hc₂ with ⟨rfl, rfl, hs₂⟩ | ⟨rfl, rfl, hs₂⟩ <;> try omega
    rename_i lo blk₁ al hi blk₂
    nu_auto
    have hn : m₁.bumpAmb.norm (.amb lo hi m₁.ambNext) = .amb lo hi m₁.ambNext := by
      simp [Mem.norm, Mem.bumpAmb, h₁.amb, Mem.aliveB, hH, hL, hHa, hLa]
    have hs₀ : Mem.Store m₁.bumpAmb .i64 (.amb lo hi m₁.ambNext) (.int 11) _ :=
      .mk (by rw [hn]; exact .amb hH hHa (by simp [hHs, Mem.Chunk.size])) hH rfl
    have hw₂ := (Mem.store_pres hs₀ (Mem.bumpAmb_pres _ hw₁).1).1
    refine nu_store ⟨_, _, _, rfl, rfl, hs₀⟩ fun p v m' hp hv hs => ?_
    cases hp; cases hv
    cases hs with
    | mk hr hb he =>
      rw [hn] at hr
      cases hr with
      | amb =>
        have hb' : m₁.blocks hi = _ := hb
        rw [hH] at hb'; cases hb'; cases he
        nu_auto
        refine nu_load_ints (ws := Mem.bytesOf 11) (off := 0) hw₂ (by decide) (by simp [evalPtr, evalExpr, Locals.set, hhi])
          (Bridge.update_self _ _ _) (by simpa [Mem.setBytes] using hHa) (by simp [Mem.setBytes, hHs, Mem.Chunk.size])
          (by decide) ?_ ?_
        · have := getBytes_setBytes H 0 ((Mem.bytesOf 11).map AByte.int)
          simpa [Mem.Chunk.size, Mem.bytesOf] using this
        · nu_auto
          exact noUB_ret _ _ _ _ _ _ _ rfl hR

set_option maxHeartbeats 1000000 in
theorem p03_noUB : NoUB (PL fm p03) (RetsIn [11, 0]) (start p03) := by
  unfold start p03 twoLongs addrTest
  refine nu_scope_wf wf_empty (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
    fun hw => ?_
  apply nu_seq
  refine nu_store_blk hw rfl rfl rfl rfl (by decide) (by decide) rfl fun hw => ?_
  nu_auto
  refine nu_scope_wf hw (by decide) ⟨plXY 16, Examples.consistent_of rfl (by place) (by place)⟩ fun hw => ?_
  apply nu_seq
  refine nu_store_blk hw rfl rfl rfl rfl (by decide) (by decide) rfl fun hw => ?_
  nu_auto
  refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  nu_auto
  refine nu_ptrToInt_fresh (off := 8) hw rfl rfl rfl rfl (by decide) fun a hva hw => ?_
  nu_auto
  refine nu_ptrToInt_fresh (off := 0) hw rfl rfl rfl rfl (by decide) fun c hvc hw => ?_
  obtain ⟨ha8, hapos, halt, -, -⟩ := hva
  obtain ⟨hc8, hcpos, hclt, -, -⟩ := hvc
  simp only [blockAlign] at ha8 hc8
  have halt' : a + 8 < 2 ^ 64 := halt
  have hclt' : c + 8 < 2 ^ 64 := hclt
  clear halt hclt
  nu_auto
  by_cases heq : BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 c
  · refine nu_ite (b := true) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq]) ?_
    have hc : c = a + 8 := (Bridge.ofNat_inj (by omega) (by omega) heq).symm
    subst hc
    simp only [↓reduceIte]
    apply nu_seq; apply nu_assign rfl; apply nu_skipSeq; apply nu_assign rfl; apply nu_skipSeq
    refine p03_rest fm (lo := 0) (hi := 1) (al := a) hw ?_ ?_ ?_ (retsIn_of_mem (by decide))
    · refine ⟨by decide, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, by omega⟩
      intro b h1 h2
      simp [Mem.update, Mem.alloc, Mem.empty, h1, h2]
    · rfl
    · rfl
  · refine nu_ite (b := false) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq]) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    nu_auto
    refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by decide) (by simp [Mem.setBytes]) ?_
    nu_auto
    refine nu_ptrToInt_known (off := 8) hw rfl rfl rfl rfl (by simp [Mem.setBytes]) fun hw => ?_
    nu_auto
    refine nu_ptrToInt_known (off := 0) hw rfl rfl rfl rfl (by simp [Mem.setBytes]) fun hw => ?_
    nu_auto
    by_cases heq' : BitVec.ofNat 64 (c + 8) = BitVec.ofNat 64 a
    · refine nu_ite (b := true) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq']) ?_
      have ha : a = c + 8 := (Bridge.ofNat_inj (by omega) (by omega) heq').symm
      subst ha
      simp only [↓reduceIte]
      apply nu_seq; apply nu_assign rfl; apply nu_skipSeq; apply nu_assign rfl; apply nu_skipSeq
      refine p03_rest fm (lo := 1) (hi := 0) (al := c) hw ?_ ?_ ?_ (retsIn_of_mem (by decide))
      · refine ⟨by decide, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, by omega⟩
        intro b h1 h2
        simp [Mem.update, Mem.alloc, Mem.empty, h1, h2]
      · rfl
      · rfl
    · refine nu_ite (b := false) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq']) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact noUB_ret _ _ _ _ _ _ 0 rfl (retsIn_of_mem (by decide))

set_option maxHeartbeats 1000000 in
theorem probe_p03_none : VerdictNone fm p03 11 [0] := by
  show (Behaves (PL fm p03) (start p03) (.term [.retOut 11]) ∧
        Behaves (PL fm p03) (start p03) (.term [.retOut 0]) ∧ Safe (PL fm p03) (start p03)) ∧
      ∀ tr, Behaves (PL fm p03) (start p03) (.term tr) → ∃ w ∈ [11, 0], tr = [.retOut w]
  refine ⟨⟨?_, addrTest_apart fm rest03, (p03_noUB fm).safe⟩, fun _ hb => (p03_noUB fm).term hb⟩
  apply term_of_ret
  · unfold start p03 twoLongs addrTest rest03
    adj_prefix
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 0 8) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 8) rfl (by decide) (.mk (.known rfl rfl rfl) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.intToPtr rfl (.two (b₁ := 0) (b₂ := 1) (a₁ := 8) (a₂ := 16) (by decide)
      ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.amb rfl rfl (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.int (by decide) (Examples.exposeFrags_noFrag (by decide)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    exact .refl _
  · simp [evalExpr, Locals.set]; decide
  · all_dead

end Probes

/-! ### A byte-wise copy loop (p05 and p06) -/

/-- `for (unsigned long i = 0; i < sizeof p; i++) d[i] = s[i];`, from the
test on: `sizeof p` is 8, and `d[i]`, `s[i]` are `*(d + i)`, `*(s + i)`
(`unsigned char` elements, so the byte offset is `i`). -/
def copyLoop : Stmt :=
  .loop (.binop .ltu (.var "i") (.const 8))           -- i < sizeof p
    (.seq (.ptrAdd "si" (.var "s") (.var "i"))        -- s + i
    (.seq (.load "c" .u8 (.var "si"))                 -- s[i]
    (.seq (.ptrAdd "di" (.var "d") (.var "i"))        -- d + i
    (.seq (.store .u8 (.var "di") (.var "c"))         -- d[i] = s[i];
      (.assign "i" (.binop .add (.var "i") (.const 1)))))))  -- i++

theorem toInt_small {j : Nat} (h : j < 8) : (BitVec.ofNat 64 j).toInt = (j : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp
  split <;> omega

theorem ofNat_succ (j : Nat) : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem truncate_ofBytes_single (w : BitVec 8) : (Mem.ofBytes [w]).truncate 8 = w := by
  rw [Bridge.ofBytes_single]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Byte `i` of the address `A`. -/
def addrByte (A i : Nat) : BitVec 8 := (Mem.bytesOf (BitVec.ofNat 64 A)).getD i 0

theorem exposeFrags_known {m m' : Mem} {xb xo ax j : Nat} {X : Block} (hX : m.blocks xb = some X)
    (hXa : X.alive) (hXad : X.addr = some ax) (h : Mem.ExposeFrags m [.frag (.blk xb xo) j] m') :
    m' = m.update xb { X with exposed := true } := by
  cases h with
  | fragLive _ ht hx =>
    cases hx
    obtain ⟨blk, a, m₂, blk₁, hb', -, hr, hb₁, rfl, rfl⟩ := ptrToInt_blk_inv ht
    obtain ⟨blk', hb'', -, ⟨ha', rfl⟩ | ⟨ha', -, rfl⟩⟩ := reveal_inv hr
    · rw [hX] at hb₁; cases hb₁; rfl
    · rw [hX] at hb''; cases hb''; rw [hXad] at ha'; cases ha'
  | fragDead hl => exact absurd ⟨X, hX, hXa⟩ hl
  | other h => exact absurd rfl (h _ _)

theorem intBytes_frag {m : Mem} {xb xo ax j : Nat} {X : Block} (hX : m.blocks xb = some X)
    (hXa : X.alive) (hXad : X.addr = some ax) :
    Mem.intBytes m [.frag (.blk xb xo) j] = some [addrByte (ax + xo) j] := by
  simp [Mem.intBytes, Mem.intByte, Mem.ptrAddr, Mem.norm, hX, hXa, hXad, addrByte]

theorem exposed_self {X : Block} (h : X.exposed = true) : { X with exposed := true } = X := by
  cases X; simp_all

/-- The loop copies the eight fragments of a pointer into a live revealed
exposed block `xb` (at `ax`, offset `xo`) from block `sb` to block `db` as
the integer bytes of its address, and changes nothing else. -/
theorem nu_copy {fm : FloatModel} {body : Stmt} {R : List Event → Prop} {k : Cont} {sb db xb xo ax : Nat} {S X : Block} {env₀ : Locals}
    {m₀ : Mem} {E : Bool} (hsd : sb ≠ db) (hxd : xb ≠ db)
    (hS : m₀.blocks sb = some S) (hSa : S.alive) (hSs : S.size = 8)
    (hSc : ∀ i < 8, S.contents i = .frag (.blk xb xo) i)
    (hX : m₀.blocks xb = some X) (hXa : X.alive) (hXe : X.exposed) (hXad : X.addr = some ax) (hxo : xo ≤ X.size)
    (hs : env₀ "s" = .ptr (.blk sb 0)) (hd : env₀ "d" = .ptr (.blk db 0))
    (hrest : ∀ env m D, (∀ v, v ≠ "i" → v ≠ "si" → v ≠ "c" → v ≠ "di" → env v = env₀ v) → m.WF →
      m.blocks db = some D → D.alive → D.size = 8 → D.exposed = E → (∀ i < 8, D.contents i = .int (addrByte (ax + xo) i)) →
      (∀ b, b ≠ db → m.blocks b = m₀.blocks b) → m.ambChoice = m₀.ambChoice → m.ambNext = m₀.ambNext →
      NoUB (PL fm body) R (.run .skip k env [] m)) :
    ∀ n j, j + n = 8 → ∀ env m D, (∀ v, v ≠ "i" → v ≠ "si" → v ≠ "c" → v ≠ "di" → env v = env₀ v) →
      env "i" = .int (BitVec.ofNat 64 j) → m.WF →
      m.blocks db = some D → D.alive → D.size = 8 → D.exposed = E → (∀ i < j, D.contents i = .int (addrByte (ax + xo) i)) →
      (∀ b, b ≠ db → m.blocks b = m₀.blocks b) → m.ambChoice = m₀.ambChoice → m.ambNext = m₀.ambNext →
      NoUB (PL fm body) R (.run copyLoop k env [] m) := by
  intro n
  induction n with
  | zero =>
    intro j hj env m D henv hi hw hD hDa hDs hDe hDc hfr hac han
    simp at hj; subst hj
    refine nu_loop (b := false) (by simp [evalCond, evalExpr, hi, BinOp.eval]) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hrest env m D henv hw hD hDa hDs hDe hDc hfr hac han
  | succ n ih =>
    intro j hj env m D henv hi hw hD hDa hDs hDe hDc hfr hac han
    have hj8 : j < 8 := by omega
    have hjb : (BitVec.ofNat 64 j) < 8 := by
      rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]; omega
    refine nu_loop (b := true) (by simp [evalCond, evalExpr, hi, BinOp.eval,
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), hj8]) ?_
    simp only [↓reduceIte]
    have hS' : m.blocks sb = some S := by rw [hfr sb hsd]; exact hS
    have hX' : m.blocks xb = some X := by rw [hfr xb hxd]; exact hX
    have hti := toInt_small hj8
    apply nu_seq
    refine nu_ptrAdd_blk (off := 0) (n := BitVec.ofNat 64 j) (by simp [evalPtr, evalExpr, henv "s" (by decide) (by decide) (by decide)
      (by decide), hs]) (by simp [evalInt, evalExpr, hi]) hS' hSa (by rw [hti]; omega) (by rw [hti, hSs]; omega) ?_
    simp only [hti, Int.zero_add, Int.toNat_natCast]
    apply nu_skipSeq; apply nu_seq
    have hgb : Mem.getBytes S j Mem.Chunk.u8.size = [.frag (.blk xb xo) j] := by
      simp [Mem.getBytes, Mem.Chunk.size, hSc j hj8]
    have hX₁ : (m.update xb { X with exposed := true }).blocks xb = some X := by
      rw [exposed_self hXe]; exact Bridge.update_self _ _ _
    refine nu_load_blk (off := j) hw (by simp [evalPtr, evalExpr, Locals.set]) hS' hSa
      (by simp [Mem.Chunk.size, hSs]; omega) (by simp [Mem.Chunk.size, Nat.mod_one]) ?_ ?_
    · rw [hgb]
      exact ⟨_, _, .int (by decide) (.fragLive ⟨X, hX', hXa⟩ (.blk hX' hxo (.mk (.known hX' hXa hXad) hX')) .nil)
        (intBytes_frag hX₁ hXa hXad)⟩
    intro m₁ v hdec hw₁
    rw [hgb] at hdec
    have hv : v = .int (Mem.ofBytes [addrByte (ax + xo) j]) ∧ m₁ = m.update xb { X with exposed := true } := by
      cases hdec with
      | int _ hx hi' =>
        have := exposeFrags_known hX' hXa hXad hx; subst this
        rw [intBytes_frag hX₁ hXa hXad] at hi'; cases hi'; exact ⟨rfl, rfl⟩
      | indet _ hx hi' =>
        have := exposeFrags_known hX' hXa hXad hx; subst this
        rw [intBytes_frag hX₁ hXa hXad] at hi'; cases hi'
    obtain ⟨rfl, rfl⟩ := hv
    rw [exposed_self hXe] at hw₁ ⊢
    have hm₁ : ∀ b, (m.update xb X).blocks b = m.blocks b := by
      intro b; by_cases h : b = xb
      · subst h; rw [Bridge.update_self, hX']
      · rw [Bridge.update_ne _ _ h]
    have hac₁ : (m.update xb X).ambChoice = m₀.ambChoice := hac
    have han₁ : (m.update xb X).ambNext = m₀.ambNext := han
    generalize m.update xb X = m₁ at hm₁ hw₁ hac₁ han₁ ⊢
    have hD₁ : m₁.blocks db = some D := by rw [hm₁]; exact hD
    apply nu_skipSeq; apply nu_seq
    refine nu_ptrAdd_blk (off := 0) (n := BitVec.ofNat 64 j) (by simp [evalPtr, evalExpr, Locals.set,
      henv "d" (by decide) (by decide) (by decide) (by decide), hd]) (by simp [evalInt, evalExpr, Locals.set, hi])
      hD₁ hDa (by rw [hti]; omega) (by rw [hti, hDs]; omega) ?_
    simp only [hti, Int.zero_add, Int.toNat_natCast]
    apply nu_skipSeq; apply nu_seq
    refine nu_store_blk (off := j) (v := .int (Mem.ofBytes [addrByte (ax + xo) j])) hw₁ (by simp [evalPtr, evalExpr, Locals.set]) (by simp [evalExpr, Locals.set])
      hD₁ hDa (by simp [Mem.Chunk.size, hDs]; omega) (by simp [Mem.Chunk.size, Nat.mod_one]) rfl fun hw₂ => ?_
    apply nu_skipSeq
    refine nu_assign (v := .int (BitVec.ofNat 64 (j + 1))) (by simp [evalExpr, Locals.set, hi, BinOp.eval]; exact ofNat_succ j) ?_
    apply nu_skipLoop
    refine ih (j + 1) (by omega) _ _ _ ?_ (by simp [Locals.set]) hw₂ (Bridge.update_self _ _ _)
      (by simpa [Mem.setBytes] using hDa) (by simpa [Mem.setBytes] using hDs) (by simpa [Mem.setBytes] using hDe) ?_ ?_ ?_ ?_
    · intro v h1 h2 h3 h4
      simp [Locals.set, h1, h2, h3, h4]
      exact henv v h1 h2 h3 h4
    · intro i hi'
      simp only [Mem.setBytes]
      by_cases hij : i = j
      · subst hij; simp [truncate_ofBytes_single]
      · have : ¬ (j ≤ i ∧ i < j + 1) := by omega
        simp only [List.length_singleton, this, ↓reduceIte]
        exact hDc i (by omega)
    · intro b hb
      rw [Bridge.update_ne _ _ hb, hm₁, hfr b hb]
    · simp [Mem.update, hac₁]
    · simp [Mem.update, han₁]

theorem exposeFrags_fresh {m m' : Mem} {xb xo j : Nat} {X : Block} (hX : m.blocks xb = some X)
    (hXa : X.alive) (hXad : X.addr = none) (h : Mem.ExposeFrags m [.frag (.blk xb xo) j] m') :
    ∃ a, Mem.ValidAddr m xb X a ∧
      m' = (m.update xb { X with addr := some a }).update xb { { X with addr := some a } with exposed := true } := by
  cases h with
  | fragLive _ ht hx =>
    cases hx
    obtain ⟨blk, a, m₂, blk₁, hb', -, hr, hb₁, rfl, rfl⟩ := ptrToInt_blk_inv ht
    obtain ⟨blk', hb'', -, ⟨ha', rfl⟩ | ⟨ha', hv, rfl⟩⟩ := reveal_inv hr
    · rw [hX] at hb''; cases hb''; rw [hXad] at ha'; cases ha'
    · rw [hX] at hb''; cases hb''; rw [Bridge.update_self] at hb₁; cases hb₁; exact ⟨a, hv, rfl⟩
  | fragDead hl => exact absurd ⟨X, hX, hXa⟩ hl
  | other h => exact absurd rfl (h _ _)

/-- Integer bytes read as a pointer: an integer-to-pointer conversion. -/
theorem decode_ptr_ints {m m' : Mem} {ws : List (BitVec 8)} {v : Val} (h : Mem.Decode m .ptr (ws.map .int) m' v) :
    ∃ p, Mem.IntToPtr m (Mem.ofBytes ws) p ∧ m' = m.bumpAmb ∧ v = .ptr p := by
  cases h with
  | ptrWhole hp =>
    cases ws with
    | nil => simp [Mem.wholePtr] at hp
    | cons w ws => simp [Mem.wholePtr] at hp
  | ptrInts _ hx hi hp =>
    have := revealFrags_noFrag_inv hx (noFrag_ints ws); subst this
    rw [intBytes_ints] at hi; cases hi; exact ⟨_, hp, rfl, rfl⟩
  | int hc => exact absurd rfl hc
  | indet hc => exact absurd rfl hc
  | ptrIndet _ hx hi =>
    have := revealFrags_noFrag_inv hx (noFrag_ints ws); subst this
    rw [intBytes_ints] at hi; cases hi

theorem decode_ptr_ints_ex {m : Mem} {ws : List (BitVec 8)} {p : Ptr} (hp : Mem.IntToPtr m (Mem.ofBytes ws) p) :
    Mem.Decode m .ptr (ws.map .int) m.bumpAmb (.ptr p) :=
  .ptrInts (by cases ws <;> simp [Mem.wholePtr]) (Examples.revealFrags_noFrag (noFrag_ints ws))
    (intBytes_ints m ws) hp

/-- The bytes of a block holding the integer bytes of address `A`. -/
theorem getBytes_addr {D : Block} {A : Nat} (h : ∀ i < 8, D.contents i = .int (addrByte A i)) :
    Mem.getBytes D 0 8 = (Mem.bytesOf (BitVec.ofNat 64 A)).map .int := by
  apply List.ext_getElem (by simp [Mem.getBytes, Mem.bytesOf])
  intro i h₁ h₂
  simp [Mem.getBytes] at h₁
  simp [Mem.getBytes, h i h₁, addrByte, Mem.bytesOf, h₁]

/-- A load of one fragment of a pointer to a live block is defined. -/
theorem decode_frag_ex {m : Mem} {c : Mem.Chunk} {b off i : Nat} {B : Block} (hc : c ≠ .ptr) (hw : m.WF)
    (hb : m.blocks b = some B) (hal : B.alive) (ho : off ≤ B.size) :
    ∃ m' v, Mem.Decode m c [.frag (.blk b off) i] m' v := by
  obtain ⟨pl, hcs⟩ := hw.consistent
  obtain ⟨m₁, v, ht⟩ := ptrToInt_exists hcs hb hal (hw.died b B hb hal) ho
  have hx : Mem.ExposeFrags m [.frag (.blk b off) i] m₁ := .fragLive ⟨B, hb, hal⟩ ht .nil
  cases h : Mem.intBytes m₁ [.frag (.blk b off) i] with
  | some ws => exact ⟨_, _, .int hc hx h⟩
  | none => exact ⟨_, _, .indet (fun h => absurd h hc) hx h⟩

/-- The continuation of p05 after the copy loop. -/
def p05_tail : Stmt :=
  .seq (.load "qv" .ptr (.var "q"))                   -- q
  (.seq (.load "v" .i64 (.var "qv"))                  -- *q
    (.ret (.var "v")))                                -- return (int)*q;

/-- p05 from the copy loop on: `x` (block 0) holds 5 and is unrevealed, `p`
(block 1) holds `&x`, and `q` (block 2) is the copy's destination. -/
theorem p05_loop {fm : FloatModel} {body : Stmt} {R : List Event → Prop} {k : Cont} {env : Locals} {m : Mem} {X S D : Block}
    (hw : m.WF) (hX : m.blocks 0 = some X) (hXa : X.alive) (hXs : X.size = 8) (hXad : X.addr = none)
    (hXc : Mem.getBytes X 0 8 = (Mem.bytesOf (5 : BitVec 64)).map .int)
    (hS : m.blocks 1 = some S) (hSa : S.alive) (hSs : S.size = 8) (hSe : S.exposed = false)
    (hSc : ∀ i < 8, S.contents i = .frag (.blk 0 0) i)
    (hD : m.blocks 2 = some D) (hDa : D.alive) (hDs : D.size = 8) (hDe : D.exposed = false)
    (hoth : ∀ b, 2 < b → m.blocks b = none)
    (hs : env "s" = .ptr (.blk 1 0)) (hd : env "d" = .ptr (.blk 2 0)) (hq : env "q" = .ptr (.blk 2 0))
    (hi : env "i" = .int 0) (hR : R [.retOut 5]) :
    NoUB (PL fm body) R (.run copyLoop (.seq p05_tail k) env [] m) := by
  unfold copyLoop
  refine nu_loop (b := true) (by simp [evalCond, evalExpr, hi, BinOp.eval]) ?_
  simp only [↓reduceIte]
  apply nu_seq
  refine nu_ptrAdd_blk (off := 0) (n := 0) (by simp [evalPtr, evalExpr, hs]) (by simp [evalInt, evalExpr, hi])
    hS hSa (by decide) (by simp [hSs]) ?_
  apply nu_skipSeq; apply nu_seq
  have hgb : Mem.getBytes S 0 Mem.Chunk.u8.size = [.frag (.blk 0 0) 0] := by
    simp [Mem.getBytes, Mem.Chunk.size, hSc 0 (by decide)]
  refine nu_load_blk (off := 0) hw (by simp [evalPtr, evalExpr, Locals.set]) hS hSa
    (by simp [Mem.Chunk.size, hSs]) (by simp [Mem.Chunk.size]) ?_ ?_
  · rw [hgb]; exact decode_frag_ex (by decide) hw hX hXa (by omega)
  intro m₁ v hdec hw₁
  rw [hgb] at hdec
  -- The load reveals and exposes `x`, at some address `a`.
  have hv : ∃ a, Mem.ValidAddr m 0 X a ∧ v = .int (Mem.ofBytes [addrByte a 0]) ∧
      m₁ = (m.update 0 { X with addr := some a }).update 0 { { X with addr := some a } with exposed := true } := by
    cases hdec with
    | int _ hx hi' =>
      obtain ⟨a, hva, rfl⟩ := exposeFrags_fresh hX hXa hXad hx
      have hib := intBytes_frag (xo := 0) (j := 0) (Bridge.update_self (m.update 0 { X with addr := some a }) 0
        { { X with addr := some a } with exposed := true }) hXa rfl
      cases hib.symm.trans hi'
      exact ⟨a, hva, by simp, rfl⟩
    | indet _ hx hi' =>
      obtain ⟨a, hva, rfl⟩ := exposeFrags_fresh hX hXa hXad hx
      have hib := intBytes_frag (xo := 0) (j := 0) (Bridge.update_self (m.update 0 { X with addr := some a }) 0
        { { X with addr := some a } with exposed := true }) hXa rfl
      cases hib.symm.trans hi'
  obtain ⟨a, hva, rfl, rfl⟩ := hv
  have hab : a + 8 < 2 ^ 64 := by have := hva.2.2.1; omega
  generalize hX₁d : { { X with addr := some a } with exposed := true } = X₁ at hw₁ ⊢
  have hX₁ : ((m.update 0 { X with addr := some a }).update 0 X₁).blocks 0 = some X₁ := Bridge.update_self _ _ _
  have hm₁ : ∀ b, b ≠ 0 → ((m.update 0 { X with addr := some a }).update 0 X₁).blocks b = m.blocks b := by
    intro b hb; rw [Bridge.update_ne _ _ hb, Bridge.update_ne _ _ hb]
  have hac₁ : ((m.update 0 { X with addr := some a }).update 0 X₁).ambChoice = m.ambChoice := rfl
  have han₁ : ((m.update 0 { X with addr := some a }).update 0 X₁).ambNext = m.ambNext := rfl
  generalize (m.update 0 { X with addr := some a }).update 0 X₁ = m₁ at hX₁ hm₁ hac₁ han₁ hw₁ ⊢
  subst hX₁d
  have hD₁ : m₁.blocks 2 = some D := by rw [hm₁ 2 (by decide)]; exact hD
  have hS₁ : m₁.blocks 1 = some S := by rw [hm₁ 1 (by decide)]; exact hS
  apply nu_skipSeq; apply nu_seq
  refine nu_ptrAdd_blk (off := 0) (n := 0) (by simp [evalPtr, evalExpr, Locals.set, hd])
    (by simp [evalInt, evalExpr, Locals.set, hi]) hD₁ hDa (by decide) (by simp [hDs]) ?_
  apply nu_skipSeq; apply nu_seq
  refine nu_store_blk (off := 0) (v := .int (Mem.ofBytes [addrByte a 0])) hw₁ (by simp [evalPtr, evalExpr, Locals.set])
    (by simp [evalExpr, Locals.set]) hD₁ hDa (by simp [Mem.Chunk.size, hDs]) (by simp [Mem.Chunk.size]) rfl
    fun hw₂ => ?_
  apply nu_skipSeq
  refine nu_assign (v := .int (BitVec.ofNat 64 1)) (by simp [evalExpr, Locals.set, hi, BinOp.eval]) ?_
  apply nu_skipLoop
  refine nu_copy (m₀ := m₁) (env₀ := env) (E := false) (by decide) (by decide) hS₁ hSa hSs hSc hX₁ hXa rfl rfl
    (by simp [hXs]) hs hd ?_ 7 1 rfl _ _ _ ?_ (by simp [Locals.set]) hw₂ (Bridge.update_self _ _ _)
    (by simpa [Mem.setBytes] using hDa) (by simpa [Mem.setBytes] using hDs) (by simpa [Mem.setBytes] using hDe) ?_
    (fun b hb => Bridge.update_ne _ _ hb) rfl rfl
  rotate_left
  · intro v h1 h2 h3 h4
    simp [Locals.set, h1, h2, h3, h4]
  · intro i hi'
    have : i = 0 := by omega
    subst this; simp [Mem.setBytes, truncate_ofBytes_single]
  -- After the loop: `q` holds the integer bytes of `a`.
  intro env' m' D' henv' hw' hD' hDa' hDs' hDe' hDc' hfr' hac' han'
  unfold p05_tail
  apply nu_skipSeq; apply nu_seq
  have hq' : env' "q" = .ptr (.blk 2 0) := by rw [henv' "q" (by decide) (by decide) (by decide) (by decide), hq]
  have hgb' : Mem.getBytes D' 0 Mem.Chunk.ptr.size = (Mem.bytesOf (BitVec.ofNat 64 a)).map .int := by
    simpa [Mem.Chunk.size] using getBytes_addr hDc'
  have hX' := (hfr' 0 (by decide)).trans hX₁
  have hS' : m'.blocks 1 = some S := (hfr' 1 (by decide)).trans hS₁
  have hoth' : ∀ b, 2 < b → m'.blocks b = none := fun b hb => by
    rw [hfr' b (Nat.ne_of_gt hb), hm₁ b (Nat.ne_of_gt (Nat.lt_trans (by decide) hb)), hoth b hb]
  have hat : (BitVec.ofNat 64 a).toNat = a := Bridge.ofNat_toNat (by omega)
  have hcand : ∀ b B a', Mem.Cand m' (BitVec.ofNat 64 a).toNat b B a' → b = 0 ∧ a' = a ∧ B.size = 8 := by
    rintro b B a' ⟨hb, -, he, ha, -, -⟩
    rcases b with _ | _ | _ | b
    · rw [hX'] at hb; cases hb; simp at ha; exact ⟨rfl, ha.symm, hXs⟩
    · rw [hS'] at hb; cases hb; simp [hSe] at he
    · rw [hD'] at hb; cases hb; simp [hDe'] at he
    · rw [hoth' _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 b))] at hb; cases hb
  have hc0 : Mem.Cand m' (BitVec.ofNat 64 a).toNat 0 _ a := ⟨hX', hXa, rfl, rfl, by rw [hat]; exact Nat.le_refl _, by rw [hat]; exact Nat.le_add_right _ _⟩
  refine nu_load_blk (off := 0) hw' (by simp [evalPtr, evalExpr, hq']) hD' hDa' (by simp [Mem.Chunk.size, hDs'])
    (by simp [Mem.Chunk.size]) ?_ ?_
  · rw [hgb']
    exact ⟨_, _, decode_ptr_ints_ex (by rw [Bridge.ofBytes_bytesOf]; exact .one hc0 fun b' B' a' h => (hcand _ _ _ h).1)⟩
  intro m'' v hdec hw''
  rw [hgb'] at hdec
  obtain ⟨p, hp, rfl, rfl⟩ := decode_ptr_ints hdec
  rw [Bridge.ofBytes_bytesOf] at hp
  have hpv : p = .blk 0 0 := by
    cases hp with
    | none hn => exact absurd hc0 (hn _ _ _)
    | one hc _ => obtain ⟨rfl, rfl, -⟩ := hcand _ _ _ hc; simp [hat]
    | two _hne h1 h2 he1 he2 =>
      obtain ⟨-, rfl, hs1⟩ := hcand _ _ _ h1
      obtain ⟨-, rfl, -⟩ := hcand _ _ _ h2
      omega
  subst hpv
  apply nu_skipSeq; apply nu_seq
  refine nu_load_ints (ws := Mem.bytesOf 5) hw'' (by decide) (by simp [evalPtr, evalExpr, Locals.set]) hX' hXa
    (by simp [Mem.Chunk.size, hXs]) (by simp [Mem.Chunk.size]) hXc ?_
  apply nu_skipSeq
  exact noUB_ret _ _ _ _ _ _ (Mem.ofBytes (Mem.bytesOf 5)) (by simp [evalExpr, Locals.set]) hR

/-- An execution of the copy loop, as in `nu_copy`. -/
theorem star_copy {fm : FloatModel} {body : Stmt} {k : Cont} {sb db xb xo ax : Nat} {S X : Block} {env₀ : Locals}
    {m₀ : Mem} (hsd : sb ≠ db) (hxd : xb ≠ db)
    (hS : m₀.blocks sb = some S) (hSa : S.alive) (hSs : S.size = 8)
    (hSc : ∀ i < 8, S.contents i = .frag (.blk xb xo) i)
    (hX : m₀.blocks xb = some X) (hXa : X.alive) (hXe : X.exposed) (hXad : X.addr = some ax) (hxo : xo ≤ X.size)
    (hs : env₀ "s" = .ptr (.blk sb 0)) (hd : env₀ "d" = .ptr (.blk db 0)) :
    ∀ n j, j + n = 8 → ∀ (env : Locals) (m : Mem) (D : Block),
      (∀ v, v ≠ "i" → v ≠ "si" → v ≠ "c" → v ≠ "di" → env v = env₀ v) →
      env "i" = .int (BitVec.ofNat 64 j) →
      m.blocks db = some D → D.alive → D.size = 8 → (∀ i < j, D.contents i = .int (addrByte (ax + xo) i)) →
      (∀ b, b ≠ db → m.blocks b = m₀.blocks b) →
      ∃ env' m' D', Star (PL fm body) (.run copyLoop k env [] m) [] (.run .skip k env' [] m') ∧
        (∀ v, v ≠ "i" → v ≠ "si" → v ≠ "c" → v ≠ "di" → env' v = env₀ v) ∧
        m'.blocks db = some D' ∧ D'.alive ∧ D'.size = 8 ∧ D'.exposed = D.exposed ∧
        (∀ i < 8, D'.contents i = .int (addrByte (ax + xo) i)) ∧
        (∀ b, b ≠ db → m'.blocks b = m₀.blocks b) ∧ m'.ambChoice = m.ambChoice ∧ m'.ambNext = m.ambNext := by
  intro n
  induction n with
  | zero =>
    intro j hj env m D henv hi hD hDa hDs hDc hfr
    simp at hj; subst hj
    refine ⟨env, m, D, Examples.Star.silent (.loopF (by simp [evalCond, evalExpr, hi, BinOp.eval])) (.refl _),
      henv, hD, hDa, hDs, rfl, hDc, hfr, rfl, rfl⟩
  | succ n ih =>
    intro j hj env m D henv hi hD hDa hDs hDc hfr
    have hj8 : j < 8 := by omega
    have hS' : m.blocks sb = some S := by rw [hfr sb hsd]; exact hS
    have hX' : m.blocks xb = some X := by rw [hfr xb hxd]; exact hX
    have hti := toInt_small hj8
    have hgb : Mem.getBytes S j Mem.Chunk.u8.size = [.frag (.blk xb xo) j] := by
      simp [Mem.getBytes, Mem.Chunk.size, hSc j hj8]
    have hX₁ : (m.update xb { X with exposed := true }).blocks xb = some X := by
      rw [exposed_self hXe]; exact Bridge.update_self _ _ _
    have hdec : Mem.Decode m .u8 (Mem.getBytes S j Mem.Chunk.u8.size) (m.update xb { X with exposed := true })
        (.int (Mem.ofBytes [addrByte (ax + xo) j])) := by
      rw [hgb]
      exact .int (by decide) (.fragLive ⟨X, hX', hXa⟩ (.blk hX' hxo (.mk (.known hX' hXa hXad) hX')) .nil)
        (intBytes_frag hX₁ hXa hXad)
    rw [exposed_self hXe] at hdec
    have hm₁ : ∀ b, (m.update xb X).blocks b = m.blocks b := by
      intro b; by_cases h : b = xb
      · subst h; rw [Bridge.update_self, hX']
      · rw [Bridge.update_ne _ _ h]
    have hD₁ : (m.update xb X).blocks db = some D := by rw [hm₁]; exact hD
    have hsi : ((0 : Nat) + (BitVec.ofNat 64 j).toInt).toNat = j := by rw [hti]; simp
    obtain ⟨env', m', D', hst, henv', hD', hDa', hDs', hDe', hDc', hfr', hac', han'⟩ :=
      ih (j + 1) (by omega) ((((env.set "si" (.ptr (.blk sb j))).set "c" (.int (Mem.ofBytes [addrByte (ax + xo) j]))).set "di"
          (.ptr (.blk db j))).set "i" (.int (BitVec.ofNat 64 (j + 1))))
        ((m.update xb X).update db (Mem.setBytes D j [.int (addrByte (ax + xo) j)])) _
        (fun v h1 h2 h3 h4 => by simp [Locals.set, h1, h2, h3, h4]; exact henv v h1 h2 h3 h4)
        (by simp [Locals.set]) (Bridge.update_self _ _ _)
        (by simpa [Mem.setBytes] using hDa) (by simpa [Mem.setBytes] using hDs)
        (by
          intro i hi'
          simp only [Mem.setBytes]
          by_cases hij : i = j
          · subst hij; simp
          · have : ¬ (j ≤ i ∧ i < j + 1) := by omega
            simp only [List.length_singleton, this, ↓reduceIte]
            exact hDc i (by omega))
        (fun b hb => by rw [Bridge.update_ne _ _ hb, hm₁, hfr b hb])
    refine ⟨env', m', D', ?_, henv', hD', hDa', hDs', by rw [hDe']; simp [Mem.setBytes], hDc', hfr',
      by rw [hac']; rfl, by rw [han']; rfl⟩
    unfold copyLoop
    refine Examples.Star.silent (.loopT (by simp [evalCond, evalExpr, hi, BinOp.eval,
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), hj8])) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (Step.ptrAdd (p := .blk sb 0) (n := BitVec.ofNat 64 j)
      (by simp [evalPtr, evalExpr, henv "s" (by decide) (by decide) (by decide) (by decide), hs])
      (by simp [evalInt, evalExpr, hi]) (.blk hS' hSa (by rw [hti]; omega) (by rw [hti, hSs]; omega))) ?_
    rw [commitAdd_blk, hsi]
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (Step.load (p := .blk sb j) (by simp [evalPtr, evalExpr, Locals.set])
      (.mk (.blk hS' hSa (by simp [Mem.Chunk.size, hSs]; omega) (by simp [Mem.Chunk.size, Nat.mod_one])) hS' hdec)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (Step.ptrAdd (p := .blk db 0) (n := BitVec.ofNat 64 j)
      (by simp [evalPtr, evalExpr, Locals.set, henv "d" (by decide) (by decide) (by decide) (by decide), hd])
      (by simp [evalInt, evalExpr, Locals.set, hi]) (.blk hD₁ hDa (by rw [hti]; omega) (by rw [hti, hDs]; omega))) ?_
    rw [commitAdd_blk, hsi]
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (Step.store (p := .blk db j) (v := .int (Mem.ofBytes [addrByte (ax + xo) j])) (by simp [evalPtr, evalExpr, Locals.set]) (by simp [evalExpr, Locals.set])
      (Mem.Store.mk (bs := [.int (addrByte (ax + xo) j)])
        (.blk hD₁ hDa (by simp [Mem.Chunk.size, hDs]; omega) (by simp [Mem.Chunk.size, Nat.mod_one])) hD₁
        (by simp [Mem.encode, truncate_ofBytes_single]))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (Step.assign (v := .int (BitVec.ofNat 64 (j + 1)))
      (by simp [evalExpr, Locals.set, hi, BinOp.eval]; exact ofNat_succ j)) ?_
    refine Examples.Star.silent .skipLoop ?_
    exact hst

/-- After freeing `bs`, every block not in `bs` being dead, every block is dead. -/
theorem freeAll_dead : ∀ (bs : List BlockId) (m : Mem),
    (∀ b blk, m.blocks b = some blk → b ∈ bs ∨ blk.alive = false) →
    ∀ b blk, (freeAll m bs).blocks b = some blk → blk.alive = false
  | [], m, h, b, blk, hb => by
    rcases h b blk hb with h | h
    · cases h
    · exact h
  | b₀ :: bs, m, h, b, blk, hb => by
    simp only [freeAll] at hb
    split at hb
    · rename_i blk₀ h₀
      refine freeAll_dead bs _ (fun b' blk' hb' => ?_) b blk hb
      by_cases he : b' = b₀
      · subst he; simp [Mem.free, Mem.update] at hb'; subst hb'; exact .inr rfl
      · simp [Mem.free, Mem.update, he] at hb'
        rcases h b' blk' hb' with h | h
        · simp [he] at h; exact .inl h
        · exact .inr h
    · rename_i h₀
      refine freeAll_dead bs _ (fun b' blk' hb' => ?_) b blk hb
      rcases h b' blk' hb' with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h; rw [h₀] at hb'; cases hb'
        · exact .inl h
      · exact .inr h

/-- A silent execution to a state from which some silent execution
reaches a `return` from `main` of an integer, after which every block is
dead, terminates with that integer. -/
theorem term_via {fm : FloatModel} {body : Stmt} {s : State} {st : Stmt} {k₁ : Cont} {env₁ : Locals} {m₁ : Mem}
    {v : BitVec 64} (h₁ : Star (PL fm body) s [] (.run st k₁ env₁ [] m₁))
    (h₂ : ∃ e k env m, Star (PL fm body) (.run st k₁ env₁ [] m₁) [] (.run (.ret e) k env [] m) ∧ evalExpr env e = some (.int v) ∧
      ∀ b blk, (freeAll m k.scopes).blocks b = some blk → blk.alive = false) :
    Behaves (PL fm body) s (.term [.retOut v]) := by
  obtain ⟨e, k, env, m, h, he, hd⟩ := h₂
  exact term_of_ret (Star.trans (t₂ := []) h₁ h) he hd

/-- An execution of p05 from the copy loop on, `x` being revealed at `a`
by the first iteration. -/
theorem p05_loop_term {fm : FloatModel} {body : Stmt} {k : Cont} {env : Locals} {m : Mem} {X S D : Block} {a : Nat}
    (hX : m.blocks 0 = some X) (hXa : X.alive) (hXs : X.size = 8) (hXad : X.addr = none)
    (hXc : Mem.getBytes X 0 8 = (Mem.bytesOf (5 : BitVec 64)).map .int) (hva : Mem.ValidAddr m 0 X a)
    (hS : m.blocks 1 = some S) (hSa : S.alive) (hSs : S.size = 8) (hSe : S.exposed = false)
    (hSc : ∀ i < 8, S.contents i = .frag (.blk 0 0) i)
    (hD : m.blocks 2 = some D) (hDa : D.alive) (hDs : D.size = 8) (hDe : D.exposed = false)
    (hoth : ∀ b, 2 < b → m.blocks b = none)
    (hs : env "s" = .ptr (.blk 1 0)) (hd : env "d" = .ptr (.blk 2 0)) (hq : env "q" = .ptr (.blk 2 0))
    (hi : env "i" = .int 0) (hk : 0 ∈ k.scopes ∧ 1 ∈ k.scopes ∧ 2 ∈ k.scopes) :
    ∃ e k' env' m', Star (PL fm body) (.run copyLoop (.seq p05_tail k) env [] m) [] (.run (.ret e) k' env' [] m') ∧
      evalExpr env' e = some (.int 5) ∧ ∀ b blk, (freeAll m' k'.scopes).blocks b = some blk → blk.alive = false := by
  have hab : a + 8 < 2 ^ 64 := by have := hva.2.2.1; omega
  have hat : (BitVec.ofNat 64 a).toNat = a := Bridge.ofNat_toNat (by omega)
  generalize hX₁d : { { X with addr := some a } with exposed := true } = X₁
  have hX₁ : ((m.update 0 { X with addr := some a }).update 0 X₁).blocks 0 = some X₁ := Bridge.update_self _ _ _
  have hib : Mem.intBytes ((m.update 0 { X with addr := some a }).update 0 X₁) [.frag (.blk 0 0) 0] =
      some [addrByte a 0] := by
    subst hX₁d; exact intBytes_frag (Bridge.update_self _ _ _) hXa rfl
  have hdec : Mem.Decode m .u8 (Mem.getBytes S 0 Mem.Chunk.u8.size) ((m.update 0 { X with addr := some a }).update 0 X₁)
      (.int (Mem.ofBytes [addrByte a 0])) := by
    have hgb : Mem.getBytes S 0 Mem.Chunk.u8.size = [.frag (.blk 0 0) 0] := by
      simp [Mem.getBytes, Mem.Chunk.size, hSc 0 (by decide)]
    rw [hgb]
    subst hX₁d
    exact .int (by decide) (.fragLive ⟨X, hX, hXa⟩ (.blk hX (by omega)
      (.mk (.fresh hX hXa hXad hva) (Bridge.update_self _ _ _))) .nil) hib
  have hm₁ : ∀ b, b ≠ 0 → ((m.update 0 { X with addr := some a }).update 0 X₁).blocks b = m.blocks b := by
    intro b hb; rw [Bridge.update_ne _ _ hb, Bridge.update_ne _ _ hb]
  generalize (m.update 0 { X with addr := some a }).update 0 X₁ = m₁ at hX₁ hm₁ hdec hib
  have hD₁ : m₁.blocks 2 = some D := by rw [hm₁ 2 (by decide)]; exact hD
  have hS₁ : m₁.blocks 1 = some S := by rw [hm₁ 1 (by decide)]; exact hS
  have hXe : X₁.exposed := by subst hX₁d; rfl
  have hXad₁ : X₁.addr = some a := by subst hX₁d; rfl
  have hXa₁ : X₁.alive := by subst hX₁d; exact hXa
  obtain ⟨env', m', D', hst, henv', hD', hDa', hDs', hDe', hDc', hfr', -, -⟩ :=
    star_copy (fm := fm) (body := body) (k := .seq p05_tail k) (m₀ := m₁) (env₀ := env) (by decide) (by decide)
      hS₁ hSa hSs hSc hX₁ hXa₁ hXe hXad₁ (by subst hX₁d; simp [hXs]) hs hd 7 1 rfl
      ((((env.set "si" (.ptr (.blk 1 0))).set "c" (.int (Mem.ofBytes [addrByte a 0]))).set "di"
          (.ptr (.blk 2 0))).set "i" (.int (BitVec.ofNat 64 1)))
      (m₁.update 2 (Mem.setBytes D 0 [.int (addrByte a 0)])) _
      (fun v h1 h2 h3 h4 => by simp [Locals.set, h1, h2, h3, h4])
      (by simp [Locals.set]) (Bridge.update_self _ _ _)
      (by simpa [Mem.setBytes] using hDa) (by simpa [Mem.setBytes] using hDs)
      (by intro i hi'; have : i = 0 := by omega
          subst this; simp [Mem.setBytes])
      (fun b hb => Bridge.update_ne _ _ hb)
  have hq' : env' "q" = .ptr (.blk 2 0) := by rw [henv' "q" (by decide) (by decide) (by decide) (by decide), hq]
  have hgb' : Mem.getBytes D' 0 Mem.Chunk.ptr.size = (Mem.bytesOf (BitVec.ofNat 64 a)).map .int := by
    simpa [Mem.Chunk.size] using getBytes_addr hDc'
  have hX' := (hfr' 0 (by decide)).trans hX₁
  have hS' : m'.blocks 1 = some S := (hfr' 1 (by decide)).trans hS₁
  have hc0 : Mem.Cand m' (BitVec.ofNat 64 a).toNat 0 X₁ a :=
    ⟨hX', hXa₁, hXe, hXad₁, by rw [hat]; exact Nat.le_refl _, by rw [hat]; exact Nat.le_add_right _ _⟩
  have hcand : ∀ b B a', Mem.Cand m' (BitVec.ofNat 64 a).toNat b B a' → b = 0 := by
    rintro b B a' ⟨hb, -, he, -, -, -⟩
    rcases b with _ | _ | _ | b
    · rfl
    · rw [hS'] at hb; cases hb; simp [hSe] at he
    · rw [hD'] at hb; cases hb; simp [hDe', Mem.setBytes, hDe] at he
    · rw [hfr' _ (by simp), hm₁ _ (by simp), hoth _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 b))] at hb
      cases hb
  have hit : Mem.IntToPtr m' (Mem.ofBytes (Mem.bytesOf (BitVec.ofNat 64 a))) (.blk 0 0) := by
    rw [Bridge.ofBytes_bytesOf]
    have := Mem.IntToPtr.one hc0 fun b' B' a' h => hcand _ _ _ h
    rwa [hat, Nat.sub_self] at this
  have hXs₁ : X₁.size = 8 := by subst hX₁d; exact hXs
  have hXc₁ : Mem.getBytes X₁ 0 8 = (Mem.bytesOf (5 : BitVec 64)).map .int := by subst hX₁d; exact hXc
  refine ⟨.var "v", k, (env'.set "qv" (.ptr (.blk 0 0))).set "v" (.int (Mem.ofBytes (Mem.bytesOf 5))), m'.bumpAmb,
    ?_, ?_, ?_⟩
  rotate_left
  · simp [evalExpr, Locals.set, Bridge.ofBytes_bytesOf]
  · refine freeAll_dead _ _ fun b blk hb => .inl ?_
    rcases b with _ | _ | _ | b
    · exact hk.1
    · exact hk.2.1
    · exact hk.2.2
    · have h3 : b + 1 + 1 + 1 ≠ 2 := by simp
      have h0 : b + 1 + 1 + 1 ≠ 0 := by simp
      have : m'.bumpAmb.blocks (b + 1 + 1 + 1) = none := by
        show m'.blocks _ = none
        rw [hfr' _ h3, hm₁ _ h0, hoth _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 b))]
      rw [this] at hb; cases hb
  unfold copyLoop
  refine Examples.Star.silent (.loopT (by simp [evalCond, evalExpr, hi, BinOp.eval])) ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.ptrAdd (p := .blk 1 0) (n := 0) (by simp [evalPtr, evalExpr, hs])
    (by simp [evalInt, evalExpr, hi]) (.blk hS hSa (by decide) (by simp [hSs]))) ?_
  rw [commitAdd_blk]
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.load (p := .blk 1 0) (by simp [evalPtr, evalExpr, Locals.set])
    (.mk (.blk hS hSa (by simp [Mem.Chunk.size, hSs]) (by simp [Mem.Chunk.size])) hS hdec)) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.ptrAdd (p := .blk 2 0) (n := 0) (by simp [evalPtr, evalExpr, Locals.set, hd])
    (by simp [evalInt, evalExpr, Locals.set, hi]) (.blk hD₁ hDa (by decide) (by simp [hDs]))) ?_
  rw [commitAdd_blk]
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.store (p := .blk 2 0) (v := .int (Mem.ofBytes [addrByte a 0]))
    (by simp [evalPtr, evalExpr, Locals.set]) (by simp [evalExpr, Locals.set])
    (Mem.Store.mk (bs := [.int (addrByte a 0)]) (.blk hD₁ hDa (by simp [Mem.Chunk.size, hDs])
      (by simp [Mem.Chunk.size])) hD₁ (by simp [Mem.encode, truncate_ofBytes_single]))) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent (Step.assign (v := .int (BitVec.ofNat 64 1)) (by simp [evalExpr, Locals.set, hi, BinOp.eval])) ?_
  refine Examples.Star.silent .skipLoop ?_
  refine Star.trans (t₂ := []) hst ?_
  refine Examples.Star.silent .skipSeq ?_
  unfold p05_tail
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.load (p := .blk 2 0) (by simp [evalPtr, evalExpr, hq'])
    (.mk (.blk hD' hDa' (by simp [Mem.Chunk.size, hDs']) (by simp [Mem.Chunk.size])) hD'
      (hgb' ▸ decode_ptr_ints_ex hit))) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.load (p := .blk 0 0) (by simp [evalPtr, evalExpr, Locals.set])
    (.mk (.blk hX' hXa₁ (by simp [Mem.Chunk.size, hXs₁]) (by simp [Mem.Chunk.size])) hX'
      (hXc₁ ▸ decode_ints_ex m'.bumpAmb (Mem.bytesOf 5) (by decide)))) ?_
  refine Examples.Star.silent .skipSeq ?_
  exact .refl _

section P05
variable (fm : FloatModel)

/-! ### p05_bytewise_copy (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p05_bytewise_copy.c`, the C source that the
translation `p05` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p05_source_sha256 : String :=
  "1936ae2eede63530ff56e678737c49da7556cdcf052952fd1e50a69b1772e60b"

/-- ```
int main(void) {
  long x = 5;
  long *p = &x;
  long *q;
  unsigned char *s = (unsigned char *)&p;
  unsigned char *d = (unsigned char *)&q;
  for (unsigned long i = 0; i < sizeof p; i++)
    d[i] = s[i];
  return (int)*q;
}
```
`s` and `d` are the pointers `&p` and `&q` themselves (the casts are the
identity on spike pointers); `long *q;` is a `scope` with no store. -/
def p05 : Stmt :=
  .scope "x" 8                                        -- long x
  (.seq (.store .i64 (.var "x") (.const 5))           --   = 5;
  (.scope "p" 8                                       -- long *p
  (.seq (.store .ptr (.var "p") (.var "x"))           --   = &x;
  (.scope "q" 8                                       -- long *q;
  (.seq (.assign "s" (.var "p"))                      -- unsigned char *s = (unsigned char *)&p;
  (.seq (.assign "d" (.var "q"))                      -- unsigned char *d = (unsigned char *)&q;
  (.seq (.assign "i" (.const 0))                      -- unsigned long i = 0
  (.seq copyLoop p05_tail))))))))

theorem p05_noUB : NoUB (PL fm p05) (RetsIn [5]) (start p05) := by
  unfold start p05
  refine nu_scope_wf wf_empty (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
    fun hw => ?_
  apply nu_seq
  refine nu_store_blk hw rfl rfl rfl rfl (by decide) (by decide) rfl fun hw => ?_
  nu_auto
  refine nu_scope_wf hw (by decide)
    ⟨fun b => if b = 0 then 8 else 16, Examples.consistent_of rfl (by place) (by place)⟩ fun hw => ?_
  apply nu_seq
  refine nu_store_blk hw rfl rfl rfl rfl (by decide) (by decide) rfl fun hw => ?_
  nu_auto
  refine nu_scope_wf hw (by decide)
    ⟨fun b => if b = 0 then 8 else if b = 1 then 16 else 24, Examples.consistent_of rfl (by place) (by place)⟩
    fun hw => ?_
  nu_auto
  refine p05_loop hw rfl rfl rfl rfl ?_ rfl rfl rfl rfl ?_ rfl rfl rfl rfl ?_ rfl rfl rfl rfl (retsIn_of_mem (by decide))
  · rfl
  · intro i hi
    simp [Mem.alloc, Mem.update, Mem.empty, Mem.setBytes, hi]
  · intro b hb
    have h0 : b ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide) hb)
    have h1 : b ≠ 1 := Nat.ne_of_gt (Nat.lt_trans (by decide) hb)
    have h2 : b ≠ 2 := Nat.ne_of_gt hb
    simp [Mem.alloc, Mem.update, Mem.empty, h0, h1, h2]

set_option maxHeartbeats 1000000 in
theorem probe_p05_none : VerdictNone fm p05 5 [] := by
  show (Behaves (PL fm p05) (start p05) (.term [.retOut 5]) ∧ Safe (PL fm p05) (start p05)) ∧
      ∀ tr, Behaves (PL fm p05) (start p05) (.term tr) → ∃ w ∈ [5], tr = [.retOut w]
  refine ⟨⟨?_, (p05_noUB fm).safe⟩, fun _ hb => (p05_noUB fm).term hb⟩
  apply term_via
  · unfold start p05
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.scope (by decide)
      ⟨fun b => if b = 0 then 8 else 16, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.scope (by decide)
      ⟨fun b => if b = 0 then 8 else if b = 1 then 16 else 24, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    exact .refl _
  · refine p05_loop_term (a := 8) rfl rfl rfl rfl rfl
      (Examples.validAddr_of (fun b' blk' hne hb => by
        rcases b' with _ | _ | _ | b'
        · exact absurd rfl hne
        · simp [Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; rfl
        · simp [Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; rfl
        · simp [Mem.alloc, Mem.update, Mem.empty] at hb) (by decide) (by decide) (by decide)
        (fun b => if b = 0 then 8 else if b = 1 then 16 else 24) (Examples.consistent_of rfl (by place) (by place)) rfl)
      rfl rfl rfl rfl
      (by intro i hi; simp [Mem.alloc, Mem.update, Mem.empty, Mem.setBytes, hi])
      rfl rfl rfl rfl
      (by
        intro b hb
        have h0 : b ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide) hb)
        have h1 : b ≠ 1 := Nat.ne_of_gt (Nat.lt_trans (by decide) hb)
        have h2 : b ≠ 2 := Nat.ne_of_gt hb
        simp [Mem.alloc, Mem.update, Mem.empty, h0, h1, h2])
      rfl rfl rfl rfl (by decide)

end P05

/-- A placement of a fresh block at `A`, clear of every existing block. -/
theorem alloc_place {m : Mem} {pl : BlockId → Nat} {n A : Nat} (hc : Mem.Consistent m pl)
    (hcs : m.constraints = []) (hA8 : A % blockAlign = 0) (hA0 : 0 < A) (hAs : A + n < 2 ^ 64)
    (hdis : ∀ b blk, m.blocks b = some blk → pl b + blk.size ≤ A ∨ A + n ≤ pl b) :
    Mem.Consistent (m.alloc n).1 (fun b => if b = m.next then A else pl b) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [Mem.alloc, Mem.update, hcs]⟩
  · simp only [Mem.alloc, Mem.update] at hb
    split at hb
    · cases hb; simp [*]
    · rename_i h; simp only [h, ↓reduceIte]; exact hc.1 b blk hb
  · simp only [Mem.alloc, Mem.update] at hb hb'
    split at hb <;> split at hb'
    · rename_i h h'; exact absurd (h.trans h'.symm) hne
    · rename_i h h'; cases hb; simp only [h, h', ↓reduceIte]
      rcases hdis b' blk' hb' with h | h
      · exact .inr h
      · exact .inl h
    · rename_i h h'; cases hb'; simp only [h, h', ↓reduceIte]; exact hdis b blk hb
    · rename_i h h'; simp only [h, h', ↓reduceIte]; exact hc.2.1 b b' blk blk' hne hb hb' ‹_› ‹_›


/-! ### p06_bytewise_onepast (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p06_bytewise_onepast.c`, the C source that the
translation `p06` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p06_source_sha256 : String :=
  "e194ac92dbdb37f3f25f9424f04ed6bdacdb04a3f12b8d85ff999899b358483e"

/-- The end of p06, after the copy loop. -/
def p06_tail : Stmt :=
  .seq (.load "qv" .ptr (.var "q"))                   -- q
  (.seq (.store .i64 (.var "qv") (.const 7))          -- *q = 7;
  (.seq (.load "v" .i64 (.var "hi"))                  -- *hi
    (.ret (.var "v"))))                               -- return (int)*hi;

/-- The rest of p06, after the adjacency test:
```
  long *p = lo + 1;
  long *q;
  unsigned char *s = (unsigned char *)&p;
  unsigned char *d = (unsigned char *)&q;
  for (unsigned long i = 0; i < sizeof p; i++)
    d[i] = s[i];
  *q = 7;
  return (int)*hi;
}
``` -/
def rest06 : Stmt :=
  .seq (.ptrAdd "t" (.var "lo") (.const 8))           -- lo + 1
  (.scope "p" 8                                       -- long *p
  (.seq (.store .ptr (.var "p") (.var "t"))           --   = lo + 1;
  (.scope "q" 8                                       -- long *q;
  (.seq (.assign "s" (.var "p"))                      -- unsigned char *s = (unsigned char *)&p;
  (.seq (.assign "d" (.var "q"))                      -- unsigned char *d = (unsigned char *)&q;
  (.seq (.assign "i" (.const 0))                      -- unsigned long i = 0
  (.seq copyLoop p06_tail)))))))                      -- the copy loop, then the rest

theorem p06_rest {fm : FloatModel} {body : Stmt} {R : List Event → Prop} {m : Mem} {lo hi : BlockId} {al : Nat} {env : Locals} {k : Cont}
    (hw : m.WF) (h : Adj m lo hi al) (hcs : m.constraints = [])
    (hlo : env "lo" = .ptr (.blk lo 0)) (hhi : env "hi" = .ptr (.blk hi 0)) (hR : R [.retOut 7]) :
    NoUB (PL fm body) R (.run rest06 k env [] m) := by
  obtain ⟨L, hL, hLs, hLa, hLe, hLad⟩ := h.lo_blk
  obtain ⟨H, hH, hHs, hHa, hHe, hHad⟩ := h.hi_blk
  have hbd := h.bound
  have hlt : (lo : Nat) < m.next := hw.lt_next hL
  have hht : (hi : Nat) < m.next := hw.lt_next hH
  have hnl : m.next ≠ lo := Nat.ne_of_gt hlt
  have hnh : m.next ≠ hi := Nat.ne_of_gt hht
  have hnl' : m.next + 1 ≠ lo := Nat.ne_of_gt (Nat.lt_succ_of_lt hlt)
  have hnh' : m.next + 1 ≠ hi := Nat.ne_of_gt (Nat.lt_succ_of_lt hht)
  obtain ⟨pl, hc⟩ := hw.consistent
  have hpl : pl lo = al := (hc.1 lo L hL).2.2.2 al hLad
  have hph : pl hi = al + 8 := (hc.1 hi H hH).2.2.2 _ hHad
  have hal8 : al % 8 = 0 := by have := (hc.1 lo L hL).1; rw [hpl] at this; exact this
  unfold rest06
  apply nu_seq
  refine nu_ptrAdd_blk (off := 0) (by simp [evalPtr, evalExpr, hlo]) rfl hL hLa (by decide) (by simp [hLs]) ?_
  rw [show (((0 : Nat) : Int) + BitVec.toInt (8 : BitVec 64)).toNat = 8 from rfl]
  apply nu_skipSeq
  -- `p` and `q` go after `lo` and `hi` if there is room below 32, and at 8 and 16 otherwise.
  generalize hA : (if al < 32 then al + 16 else 8) = A
  have hA8 : A % 8 = 0 := by subst hA; split <;> omega
  have hA0 : 0 < A := by subst hA; split <;> omega
  have hAs : A + 16 < 2 ^ 64 := by subst hA; split <;> omega
  have hAlo : al + 8 ≤ A ∨ A + 16 ≤ al := by subst hA; split <;> omega
  have hAhi : al + 16 ≤ A ∨ A + 16 ≤ al + 8 := by subst hA; split <;> omega
  have hc₁ := alloc_place (n := 8) hc hcs hA8 hA0 (by omega) fun b blk hb => by
    by_cases h1 : b = lo
    · subst h1; rw [hL] at hb; cases hb; rw [hpl, hLs]; omega
    by_cases h2 : b = hi
    · subst h2; rw [hH] at hb; cases hb; rw [hph, hHs]; omega
    rw [h.others b h1 h2] at hb; cases hb
  refine nu_scope_wf hw (by decide) ⟨_, hc₁⟩ fun hw₁ => ?_
  obtain ⟨NB, hP, hNBs, hNBa, hNBe, hNBad, hNBb⟩ : ∃ B, (m.alloc 8).1.blocks m.next = some B ∧ B.size = 8 ∧
      B.alive ∧ B.exposed = false ∧ B.addr = none ∧ B.born = m.clock :=
    ⟨{ size := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
       born := m.clock, died := none }, by simp [Mem.alloc, Mem.update], rfl, rfl, rfl, rfl, rfl⟩
  have hm₁ : ∀ b, b ≠ m.next → (m.alloc 8).1.blocks b = m.blocks b := fun b hb => by
    simp [Mem.alloc, Mem.update, hb]
  have hn₁ : (m.alloc 8).1.next = m.next + 1 := rfl
  have hcs₁ : (m.alloc 8).1.constraints = [] := hcs
  have hac₁ : (m.alloc 8).1.ambChoice = m.ambChoice := rfl
  have han₁ : (m.alloc 8).1.ambNext = m.ambNext := rfl
  have hb₁ : (m.alloc 8).2 = m.next := rfl
  rw [hb₁]
  have hq₁ : (fun b => if b = m.next then A else pl b) m.next = A := by simp
  have hq₂ : ∀ b, b ≠ m.next → (fun b => if b = m.next then A else pl b) b = pl b := by intro b hb; simp [hb]
  generalize (fun b => if b = m.next then A else pl b) = pl₁ at hc₁ hq₁ hq₂
  generalize (m.alloc 8).1 = m₁ at hP hm₁ hn₁ hcs₁ hac₁ han₁ hc₁ hw₁ ⊢
  apply nu_seq
  refine nu_store_blk (off := 0) (v := .ptr (.blk lo 8)) hw₁ (by simp [evalPtr, evalExpr, Locals.set]) (by simp [evalExpr, Locals.set]) hP hNBa
    (by simp [hNBs, Mem.Chunk.size]) (by simp [Mem.Chunk.size]) rfl fun hw₂ => ?_
  generalize hSd : Mem.setBytes NB 0 (List.map (AByte.frag (Ptr.blk lo 8)) (List.range 8)) = S at hw₂ ⊢
  have hSs : S.size = 8 := by subst hSd; exact hNBs
  have hSa : S.alive := by subst hSd; exact hNBa
  have hSe : S.exposed = false := by subst hSd; exact hNBe
  have hSc : ∀ i < 8, S.contents i = .frag (.blk lo 8) i := by
    intro i hi; subst hSd; simp [Mem.setBytes, hi]
  have hP₂ : (m₁.update m.next S).blocks m.next = some S := Bridge.update_self _ _ _
  have hm₂ : ∀ b, b ≠ m.next → (m₁.update m.next S).blocks b = m.blocks b := fun b hb => by
    rw [Bridge.update_ne _ _ hb, hm₁ b hb]
  have hc₂ : Mem.Consistent (m₁.update m.next S) pl₁ := by
    refine Mem.consistent_of hc₁ (fun b blk' hb => ?_) (fun b blk' hb a ha => ?_) (by simp [Mem.update, hcs₁])
    · by_cases he : b = m.next
      · subst he; rw [hP₂] at hb; cases hb; exact ⟨NB, hP, by subst hSd; rfl, by subst hSd; rfl, by subst hSd; exact .inl rfl⟩
      · rw [Bridge.update_ne _ _ he] at hb; exact ⟨blk', hb, rfl, rfl, .inl rfl⟩
    · by_cases he : b = m.next
      · subst he; rw [hP₂] at hb; cases hb; subst hSd; simp [Mem.setBytes, hNBad] at ha
      · rw [Bridge.update_ne _ _ he] at hb; exact (hc₁.1 b blk' hb).2.2.2 a ha
  have hcs₂ : (m₁.update m.next S).constraints = [] := hcs₁
  have hn₂ : (m₁.update m.next S).next = m.next + 1 := hn₁
  have hac₂ : (m₁.update m.next S).ambChoice = m.ambChoice := hac₁
  have han₂ : (m₁.update m.next S).ambNext = m.ambNext := han₁
  generalize m₁.update m.next S = m₂ at hP₂ hm₂ hc₂ hcs₂ hn₂ hac₂ han₂ hw₂ ⊢
  clear hP hm₁ hn₁ hcs₁ hac₁ han₁ hc₁ hw₁ m₁
  apply nu_skipSeq
  have hc₃ := alloc_place (n := 8) (A := A + 8) hc₂ hcs₂ (by simp [blockAlign]; omega) (by omega) (by omega)
    fun b blk hb => by
      by_cases h0 : b = m.next
      · subst h0; rw [hP₂] at hb; cases hb; rw [hq₁, hSs]; omega
      rw [hm₂ b h0] at hb
      rw [hq₂ b h0]
      by_cases h1 : b = lo
      · subst h1; rw [hL] at hb; cases hb; rw [hpl, hLs]; omega
      by_cases h2 : b = hi
      · subst h2; rw [hH] at hb; cases hb; rw [hph, hHs]; omega
      rw [h.others b h1 h2] at hb; cases hb
  refine nu_scope_wf hw₂ (by decide) ⟨_, hc₃⟩ fun hw₃ => ?_
  obtain ⟨D, hD, hDs, hDa, hDe⟩ : ∃ B, (m₂.alloc 8).1.blocks (m.next + 1) = some B ∧ B.size = 8 ∧
      B.alive ∧ B.exposed = false :=
    ⟨{ size := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
       born := m₂.clock, died := none }, by simp [Mem.alloc, Mem.update, hn₂], rfl, rfl, rfl⟩
  have hm₃ : ∀ b, b ≠ m.next + 1 → (m₂.alloc 8).1.blocks b = m₂.blocks b := fun b hb => by
    simp [Mem.alloc, Mem.update, hn₂, hb]
  have hac₃ : (m₂.alloc 8).1.ambChoice = m.ambChoice := hac₂
  have han₃ : (m₂.alloc 8).1.ambNext = m.ambNext := han₂
  have hb₃ : (m₂.alloc 8).2 = m.next + 1 := hn₂
  rw [hb₃]
  generalize (m₂.alloc 8).1 = m₃ at hD hm₃ hac₃ han₃ hw₃ ⊢
  have hS₃ : m₃.blocks m.next = some S := by rw [hm₃ _ (Nat.ne_of_lt (Nat.lt_succ_self _))]; exact hP₂
  have hL₃ : m₃.blocks lo = some L := by rw [hm₃ _ (Ne.symm hnl'), hm₂ _ (Ne.symm hnl)]; exact hL
  have hH₃ : m₃.blocks hi = some H := by rw [hm₃ _ (Ne.symm hnh'), hm₂ _ (Ne.symm hnh)]; exact hH
  nu_auto
  refine nu_copy (m₀ := m₃) (E := false) (Nat.ne_of_lt (Nat.lt_succ_self _)) (Ne.symm hnl') hS₃ hSa hSs hSc
    hL₃ hLa hLe hLad (by simp [hLs]) rfl rfl ?_ 8 0 rfl _ _ _ (fun _ _ _ _ _ => rfl) rfl hw₃ hD hDa hDs hDe
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl) rfl rfl
  intro env' m' D' henv' hw' hD' hDa' hDs' hDe' hDc' hfr' hac' han'
  unfold p06_tail
  apply nu_skipSeq; apply nu_seq
  have hq' : env' "q" = .ptr (.blk (m.next + 1) 0) := by
    rw [henv' "q" (by decide) (by decide) (by decide) (by decide)]; simp [Locals.set]
  have hhi' : env' "hi" = .ptr (.blk hi 0) := by
    rw [henv' "hi" (by decide) (by decide) (by decide) (by decide)]; simp [Locals.set, hhi]
  have hgb' : Mem.getBytes D' 0 Mem.Chunk.ptr.size = (Mem.bytesOf (BitVec.ofNat 64 (al + 8))).map .int := by
    simpa [Mem.Chunk.size] using getBytes_addr hDc'
  have hL' : m'.blocks lo = some L := (hfr' lo (Ne.symm hnl')).trans hL₃
  have hH' : m'.blocks hi = some H := (hfr' hi (Ne.symm hnh')).trans hH₃
  have hS' : m'.blocks m.next = some S := (hfr' _ (Nat.ne_of_lt (Nat.lt_succ_self _))).trans hS₃
  have hat : (BitVec.ofNat 64 (al + 8)).toNat = al + 8 := Bridge.ofNat_toNat (by omega)
  have hcand : ∀ b B a', Mem.Cand m' (BitVec.ofNat 64 (al + 8)).toNat b B a' →
      (b = lo ∧ a' = al ∧ B.size = 8) ∨ (b = hi ∧ a' = al + 8 ∧ B.size = 8) := by
    rintro b B a' ⟨hb, -, he, ha, -, -⟩
    by_cases h1 : b = lo
    · subst h1; rw [hL'] at hb; cases hb; rw [hLad] at ha; cases ha; exact .inl ⟨rfl, rfl, hLs⟩
    by_cases h2 : b = hi
    · subst h2; rw [hH'] at hb; cases hb; rw [hHad] at ha; cases ha; exact .inr ⟨rfl, rfl, hHs⟩
    by_cases h3 : b = m.next
    · subst h3; rw [hS'] at hb; cases hb; simp [hSe] at he
    by_cases h4 : b = m.next + 1
    · rw [h4, hD'] at hb; cases hb; simp [hDe'] at he
    rw [hfr' b h4, hm₃ b h4, hm₂ b h3, h.others b h1 h2] at hb; cases hb
  have hlc : Mem.Cand m' (BitVec.ofNat 64 (al + 8)).toNat lo L al :=
    ⟨hL', hLa, hLe, hLad, by rw [hat]; omega, by rw [hat, hLs]; exact Nat.le_refl _⟩
  have hhc : Mem.Cand m' (BitVec.ofNat 64 (al + 8)).toNat hi H (al + 8) :=
    ⟨hH', hHa, hHe, hHad, by rw [hat]; exact Nat.le_refl _, by rw [hat]; omega⟩
  have hit : Mem.IntToPtr m' (Mem.ofBytes (Mem.bytesOf (BitVec.ofNat 64 (al + 8)))) (.amb lo hi m'.ambNext) := by
    refine Bridge.ofBytes_bytesOf _ ▸ .two (fun e => ?_) hlc hhc (by rw [hat, hLs]) hat
    subst e; rw [hL'] at hH'; cases hH'
    exact absurd (Option.some.inj (hLad.symm.trans hHad)) (by omega)
  refine nu_load_blk (off := 0) hw' (by simp [evalPtr, evalExpr, hq']) hD' hDa' (by simp [Mem.Chunk.size, hDs'])
    (by simp [Mem.Chunk.size]) ⟨_, _, hgb' ▸ decode_ptr_ints_ex hit⟩ ?_
  intro m'' v hdec hw''
  rw [hgb'] at hdec
  obtain ⟨p, hp, rfl, rfl⟩ := decode_ptr_ints hdec
  rw [Bridge.ofBytes_bytesOf] at hp
  have hpv : p = .amb lo hi m'.ambNext := by
    cases hp with
    | none hn => exact absurd hlc (hn _ _ _)
    | one hc hu => exact absurd ((hu _ _ _ hlc).trans (hu _ _ _ hhc).symm) h.ne
    | two _hne hc₁ hc₂ he₁ he₂ =>
      rw [hat] at he₁ he₂
      rcases hcand _ _ _ hc₁ with ⟨rfl, rfl, hs₁⟩ | ⟨rfl, rfl, hs₁⟩ <;>
      rcases hcand _ _ _ hc₂ with ⟨rfl, rfl, hs₂⟩ | ⟨rfl, rfl, hs₂⟩ <;> first | rfl | omega
  subst hpv
  apply nu_skipSeq; apply nu_seq
  have hamb : m'.ambChoice m'.ambNext = none := by rw [hac', han', hac₃, han₃]; exact h.amb
  have hn : m'.bumpAmb.norm (.amb lo hi m'.ambNext) = .amb lo hi m'.ambNext := by
    simp [Mem.norm, Mem.bumpAmb, hamb, Mem.aliveB, hH', hL', hHa, hLa]
  have hs₀ : Mem.Store m'.bumpAmb .i64 (.amb lo hi m'.ambNext) (.int 7) _ :=
    .mk (by rw [hn]; exact .amb hH' hHa (by simp [hHs, Mem.Chunk.size])) hH' rfl
  have hw₂ := (Mem.store_pres hs₀ hw'').1
  refine nu_store ⟨_, _, _, by simp [evalPtr, evalExpr, Locals.set], rfl, hs₀⟩ fun p v m'' hp hv hs => ?_
  simp [evalPtr, evalExpr, Locals.set] at hp
  cases hv; subst hp
  cases hs with
  | mk hr hb he =>
    rw [hn] at hr
    cases hr with
    | amb =>
      have hb' : m'.blocks hi = _ := hb
      rw [hH'] at hb'; cases hb'; cases he
      nu_auto
      refine nu_load_ints (ws := Mem.bytesOf 7) (off := 0) hw₂ (by decide)
        (by simp [evalPtr, evalExpr, Locals.set, hhi']) (Bridge.update_self _ _ _) (by simpa [Mem.setBytes] using hHa)
        (by simp [Mem.setBytes, hHs, Mem.Chunk.size]) (by decide) ?_ ?_
      · have := getBytes_setBytes H 0 ((Mem.bytesOf 7).map AByte.int)
        simpa [Mem.Chunk.size, Mem.bytesOf] using this
      · nu_auto
        exact noUB_ret _ _ _ _ _ _ _ rfl hR


/-- An execution of p06 from the copy loop on, `x` (block 0) at 8 and `y`
(block 1) at 16, `lo = &x`, `hi = &y`, `p` and `q` blocks 2 and 3. -/
theorem p06_loop_term {fm : FloatModel} {body : Stmt} {k : Cont} {env : Locals} {m : Mem} {X Y S D : Block}
    (hX : m.blocks 0 = some X) (hXa : X.alive) (hXs : X.size = 8) (hXe : X.exposed) (hXad : X.addr = some 8)
    (hY : m.blocks 1 = some Y) (hYa : Y.alive) (hYs : Y.size = 8) (hYe : Y.exposed) (hYad : Y.addr = some 16)
    (hS : m.blocks 2 = some S) (hSa : S.alive) (hSs : S.size = 8)
    (hSc : ∀ i < 8, S.contents i = .frag (.blk 0 8) i)
    (hD : m.blocks 3 = some D) (hDa : D.alive) (hDs : D.size = 8)
    (hoth : ∀ b, 3 < b → m.blocks b = none) (hamb : m.ambChoice m.ambNext = none)
    (hs : env "s" = .ptr (.blk 2 0)) (hd : env "d" = .ptr (.blk 3 0)) (hq : env "q" = .ptr (.blk 3 0))
    (hhi : env "hi" = .ptr (.blk 1 0)) (hi : env "i" = .int 0)
    (hk : 0 ∈ k.scopes ∧ 1 ∈ k.scopes ∧ 2 ∈ k.scopes ∧ 3 ∈ k.scopes) :
    ∃ e k' env' m', Star (PL fm body) (.run copyLoop (.seq p06_tail k) env [] m) [] (.run (.ret e) k' env' [] m') ∧
      evalExpr env' e = some (.int 7) ∧ ∀ b blk, (freeAll m' k'.scopes).blocks b = some blk → blk.alive = false := by
  obtain ⟨env', m', D', hst, henv', hD', hDa', hDs', hDe', hDc', hfr', hac', han'⟩ :=
    star_copy (fm := fm) (body := body) (k := .seq p06_tail k) (m₀ := m) (env₀ := env) (by decide) (by decide)
      hS hSa hSs hSc hX hXa hXe hXad (by simp [hXs]) hs hd 8 0 rfl env m D (fun _ _ _ _ _ => rfl) hi hD hDa hDs
      (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl)
  have hq' : env' "q" = .ptr (.blk 3 0) := by rw [henv' "q" (by decide) (by decide) (by decide) (by decide), hq]
  have hhi' : env' "hi" = .ptr (.blk 1 0) := by rw [henv' "hi" (by decide) (by decide) (by decide) (by decide), hhi]
  have hgb' : Mem.getBytes D' 0 Mem.Chunk.ptr.size = (Mem.bytesOf (BitVec.ofNat 64 16)).map .int := by
    simpa [Mem.Chunk.size] using getBytes_addr hDc'
  have hX' : m'.blocks 0 = some X := (hfr' 0 (by decide)).trans hX
  have hY' : m'.blocks 1 = some Y := (hfr' 1 (by decide)).trans hY
  have hamb' : m'.ambChoice m'.ambNext = none := by rw [hac', han']; exact hamb
  have hit : Mem.IntToPtr m' (Mem.ofBytes (Mem.bytesOf (BitVec.ofNat 64 16))) (.amb 0 1 m'.ambNext) := by
    rw [Bridge.ofBytes_bytesOf]
    exact .two (a₁ := 8) (a₂ := 16) (by decide) ⟨hX', hXa, hXe, hXad, by decide, by simp [hXs]⟩
      ⟨hY', hYa, hYe, hYad, by decide, by simp⟩ (by simp [hXs]) rfl
  have hn : m'.bumpAmb.norm (.amb 0 1 m'.ambNext) = .amb 0 1 m'.ambNext := by
    simp [Mem.norm, Mem.bumpAmb, hamb', Mem.aliveB, hX', hY', hXa, hYa]
  have hs₀ : Mem.Store m'.bumpAmb .i64 (.amb 0 1 m'.ambNext) (.int 7)
      ((m'.bumpAmb.commit (.amb 0 1 m'.ambNext) true).update 1 (Mem.setBytes Y 0 ((Mem.bytesOf 7).map .int))) :=
    .mk (by rw [hn]; exact .amb hY' hYa (by simp [hYs, Mem.Chunk.size])) hY' rfl
  refine ⟨.var "v", k, ((env'.set "qv" (.ptr (.amb 0 1 m'.ambNext))).set "v" (.int (Mem.ofBytes (Mem.bytesOf 7)))),
    (m'.bumpAmb.commit (.amb 0 1 m'.ambNext) true).update 1 (Mem.setBytes Y 0 ((Mem.bytesOf 7).map .int)), ?_, ?_, ?_⟩
  rotate_left
  · simp [evalExpr, Locals.set, Bridge.ofBytes_bytesOf]
  · refine freeAll_dead _ _ fun b blk hb => .inl ?_
    rcases b with _ | _ | _ | _ | b
    · exact hk.1
    · exact hk.2.1
    · exact hk.2.2.1
    · exact hk.2.2.2
    · have h1 : b + 1 + 1 + 1 + 1 ≠ 1 := by simp
      have h3 : b + 1 + 1 + 1 + 1 ≠ 3 := by simp
      rw [Bridge.update_ne _ _ h1] at hb
      have : m'.blocks (b + 1 + 1 + 1 + 1) = none := by
        rw [hfr' _ h3, hoth _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 4 b))]
      simp [Mem.commit, Mem.bumpAmb, hamb', this] at hb
  refine Star.trans (t₂ := []) hst ?_
  refine Examples.Star.silent .skipSeq ?_
  unfold p06_tail
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.load (p := .blk 3 0) (by simp [evalPtr, evalExpr, hq'])
    (.mk (.blk hD' hDa' (by simp [Mem.Chunk.size, hDs']) (by simp [Mem.Chunk.size])) hD'
      (hgb' ▸ decode_ptr_ints_ex hit))) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (Step.store (p := .amb 0 1 m'.ambNext) (v := .int 7)
    (by simp [evalPtr, evalExpr, Locals.set]) rfl hs₀) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  have hgb : Mem.getBytes (Mem.setBytes Y 0 ((Mem.bytesOf 7).map .int)) 0 Mem.Chunk.i64.size =
      (Mem.bytesOf 7).map .int := by
    have := getBytes_setBytes Y 0 ((Mem.bytesOf 7).map AByte.int)
    simpa [Mem.Chunk.size, Mem.bytesOf] using this
  refine Examples.Star.silent (Step.load (p := .blk 1 0) (by simp [evalPtr, evalExpr, Locals.set, hhi'])
    (.mk (.blk (Bridge.update_self _ _ _) (by simpa [Mem.setBytes] using hYa)
      (by simp [Mem.setBytes, hYs, Mem.Chunk.size]) (by decide)) (Bridge.update_self _ _ _)
      (hgb ▸ decode_ints_ex _ (Mem.bytesOf 7) (by decide)))) ?_
  refine Examples.Star.silent .skipSeq ?_
  exact .refl _


/-- `place` for blocks `0` to `3`. -/
local macro "place4" : tactic => `(tactic| first
  | (intro b blk hb
     rcases b with _ | _ | _ | _ | b <;>
       simp [Mem.alloc, Mem.update, Mem.empty, Mem.setBytes] at hb <;> subst_vars <;>
       simp [VerifiedCC.Spike.blockAlign])
  | (intro b b' blk blk' hne hb hb' ho ho'
     rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
       simp [Mem.alloc, Mem.update, Mem.empty, Mem.setBytes] at hb hb' hne <;> subst_vars <;>
       simp_all [Mem.lifetimesOverlap]))

section Probes

variable (fm : FloatModel)

attribute [local simp] plXY

/-- p06: `twoLongs` with `rest06`. -/
def p06 : Stmt := twoLongs rest06

set_option maxHeartbeats 1000000 in
theorem p06_noUB : NoUB (PL fm p06) (RetsIn [7, 0]) (start p06) := by
  unfold start p06 twoLongs addrTest
  refine nu_scope_wf wf_empty (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
    fun hw => ?_
  apply nu_seq
  refine nu_store_blk hw rfl rfl rfl rfl (by decide) (by decide) rfl fun hw => ?_
  nu_auto
  refine nu_scope_wf hw (by decide) ⟨plXY 16, Examples.consistent_of rfl (by place) (by place)⟩ fun hw => ?_
  apply nu_seq
  refine nu_store_blk hw rfl rfl rfl rfl (by decide) (by decide) rfl fun hw => ?_
  nu_auto
  refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  nu_auto
  refine nu_ptrToInt_fresh (off := 8) hw rfl rfl rfl rfl (by decide) fun a hva hw => ?_
  nu_auto
  refine nu_ptrToInt_fresh (off := 0) hw rfl rfl rfl rfl (by decide) fun c hvc hw => ?_
  obtain ⟨ha8, hapos, halt, -, -⟩ := hva
  obtain ⟨hc8, hcpos, hclt, -, -⟩ := hvc
  simp only [blockAlign] at ha8 hc8
  have halt' : a + 8 < 2 ^ 64 := halt
  have hclt' : c + 8 < 2 ^ 64 := hclt
  clear halt hclt
  nu_auto
  by_cases heq : BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 c
  · refine nu_ite (b := true) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq]) ?_
    have hc : c = a + 8 := (Bridge.ofNat_inj (by omega) (by omega) heq).symm
    subst hc
    simp only [↓reduceIte]
    apply nu_seq; apply nu_assign rfl; apply nu_skipSeq; apply nu_assign rfl; apply nu_skipSeq
    refine p06_rest (lo := 0) (hi := 1) (al := a) hw ?_ rfl rfl rfl (retsIn_of_mem (by decide))
    refine ⟨by decide, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, by omega⟩
    intro b h1 h2
    simp [Mem.update, Mem.alloc, Mem.empty, h1, h2]
  · refine nu_ite (b := false) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq]) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    nu_auto
    refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by decide) (by simp [Mem.setBytes]) ?_
    nu_auto
    refine nu_ptrToInt_known (off := 8) hw rfl rfl rfl rfl (by simp [Mem.setBytes]) fun hw => ?_
    nu_auto
    refine nu_ptrToInt_known (off := 0) hw rfl rfl rfl rfl (by simp [Mem.setBytes]) fun hw => ?_
    nu_auto
    by_cases heq' : BitVec.ofNat 64 (c + 8) = BitVec.ofNat 64 a
    · refine nu_ite (b := true) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq']) ?_
      have ha : a = c + 8 := (Bridge.ofNat_inj (by omega) (by omega) heq').symm
      subst ha
      simp only [↓reduceIte]
      apply nu_seq; apply nu_assign rfl; apply nu_skipSeq; apply nu_assign rfl; apply nu_skipSeq
      refine p06_rest (lo := 1) (hi := 0) (al := c) hw ?_ rfl rfl rfl (retsIn_of_mem (by decide))
      refine ⟨by decide, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, by omega⟩
      intro b h1 h2
      simp [Mem.update, Mem.alloc, Mem.empty, h1, h2]
    · refine nu_ite (b := false) (by simp [evalCond, evalExpr, Locals.set, BinOp.eval, heq']) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact noUB_ret _ _ _ _ _ _ 0 rfl (retsIn_of_mem (by decide))

set_option maxHeartbeats 1000000 in
theorem probe_p06_none : VerdictNone fm p06 7 [0] := by
  show (Behaves (PL fm p06) (start p06) (.term [.retOut 7]) ∧
        Behaves (PL fm p06) (start p06) (.term [.retOut 0]) ∧ Safe (PL fm p06) (start p06)) ∧
      ∀ tr, Behaves (PL fm p06) (start p06) (.term tr) → ∃ w ∈ [7, 0], tr = [.retOut w]
  refine ⟨⟨?_, addrTest_apart fm rest06, (p06_noUB fm).safe⟩, fun _ hb => (p06_noUB fm).term hb⟩
  apply term_via
  · unfold start p06 twoLongs addrTest rest06
    adj_prefix
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.scope (by decide)
      ⟨fun b => if b = 0 then 8 else if b = 1 then 16 else 24, Examples.consistent_of rfl (by place4) (by place4)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.scope (by decide)
      ⟨fun b => if b = 0 then 8 else if b = 1 then 16 else if b = 2 then 24 else 32,
        Examples.consistent_of rfl (by place4) (by place4)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    exact .refl _
  · refine p06_loop_term rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by intro i hi; simp [Mem.alloc, Mem.update, Mem.empty, Mem.setBytes, hi])
      rfl rfl rfl
      (by
        intro b hb
        have h0 : b ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide) hb)
        have h1 : b ≠ 1 := Nat.ne_of_gt (Nat.lt_trans (by decide) hb)
        have h2 : b ≠ 2 := Nat.ne_of_gt (Nat.lt_trans (by decide) hb)
        have h3 : b ≠ 3 := Nat.ne_of_gt hb
        simp [Mem.alloc, Mem.update, Mem.empty, h0, h1, h2, h3])
      rfl rfl rfl rfl rfl rfl (by decide)

end Probes

theorem getBytes_setBytes_le (B : Block) {off n off' : Nat} (bs : List AByte) (h : off + n ≤ off') :
    Mem.getBytes (Mem.setBytes B off' bs) off n = Mem.getBytes B off n := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h₁ h₂
  simp [Mem.getBytes] at h₁
  simp [Mem.getBytes, Mem.setBytes]
  intro h'; omega

theorem nu_skipEnd_wf {fm : FloatModel} {body : Stmt} {R : List Event → Prop} {k : Cont} {env : Locals} {stk : List Frame} {m : Mem}
    {b : BlockId} {blk : Block} (hw : m.WF) (hb : m.blocks b = some blk) (hal : blk.alive)
    (h : (m.free b blk).WF → NoUB (PL fm body) R (.run .skip k env stk (m.free b blk))) :
    NoUB (PL fm body) R (.run .skip (.endScope b k) env stk m) :=
  nu_skipEnd (by rw [show freeAll m [b] = m.free b blk by simp [freeAll, hb]]; exact h (Mem.free_pres hw hb hal).1)

section Probes

variable (fm : FloatModel)

attribute [local simp] plXY

/-! ### p16_dead_slot_reuse (verdict `none`) -/

/-- The SHA-256 of `tests/cerberus/p16_dead_slot_reuse.c`, the C source that the
translation `p16` below was reviewed against. scripts/cerberus_witness.py
refuses the probe if its file has another hash: change this only after
re-reviewing the translation against the new source. -/
def p16_source_sha256 : String :=
  "8d300780227e1ee2c97e9b931f11ec9510a649c658771c387cd6d7519338705a"

/-- ```
int main(void) {
  uintptr_t a[2];
  for (int i = 0; i < 2; i++) {
    char x[8];
    a[i] = (uintptr_t)&x;
  }
  return a[0] == a[1];
}
```
`int i` only takes the values 0 to 2, so `i < 2` is the unsigned
comparison `ltu`. `a[i]` is `*(a + i)`, the byte offset `8 * i`. The loop
body's block is a `scope`, so each iteration allocates a fresh `x` that
dies at the end of the iteration. The comparison's `int` result is the
returned value. -/
def p16 : Stmt :=
  .scope "a" 16                                       -- uintptr_t a[2];
  (.seq (.assign "i" (.const 0))                      -- for (int i = 0;
  (.seq (.loop (.binop .ltu (.var "i") (.const 2))    --      i < 2;
    (.seq (.scope "x" 8                               --   { char x[8];
      (.seq (.ptrToInt "t" (.var "x"))                --     (uintptr_t)&x
      (.seq (.ptrAdd "ai" (.var "a") (.binop .mul (.var "i") (.const 8)))  -- a + i
        (.store .i64 (.var "ai") (.var "t")))))       --     a[i] = ...; }
      (.assign "i" (.binop .add (.var "i") (.const 1)))))  -- i++)
  (.seq (.ptrAdd "s0" (.var "a") (.const 0))          -- a + 0
  (.seq (.load "v0" .i64 (.var "s0"))                 -- a[0]
  (.seq (.ptrAdd "s1" (.var "a") (.const 8))          -- a + 1
  (.seq (.load "v1" .i64 (.var "s1"))                 -- a[1]
    (.ret (.binop .eq (.var "v0") (.var "v1")))))))))  -- return a[0] == a[1];

set_option maxHeartbeats 1000000 in
theorem p16_noUB : NoUB (PL fm p16) (RetsIn [1, 0]) (start p16) := by
  unfold start p16
  refine nu_scope_wf wf_empty (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩
    fun hw => ?_
  nu_auto
  refine nu_loop (b := true) rfl ?_
  simp only [↓reduceIte]
  apply nu_seq
  refine nu_scope_wf hw (by decide) ⟨plXY 32, Examples.consistent_of rfl (by place) (by place)⟩ fun hw => ?_
  apply nu_seq
  refine nu_ptrToInt_fresh (off := 0) hw rfl rfl rfl rfl (by decide) fun c hvc hw => ?_
  nu_auto
  refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  nu_auto
  refine nu_store_blk hw rfl rfl rfl rfl (by decide) (by decide) rfl fun hw => ?_
  refine nu_skipEnd_wf hw rfl rfl fun hw => ?_
  nu_auto
  refine nu_loop (b := true) rfl ?_
  simp only [↓reduceIte]
  apply nu_seq
  obtain ⟨hc8, hcpos, hclt, -, -⟩ := hvc
  simp only [blockAlign] at hc8
  have hclt' : c + 8 < 2 ^ 64 := hclt
  clear hclt
  generalize hP : (if 24 ≤ c then 8 else c + 8) = P
  have hP8 : P % 8 = 0 := by subst hP; split <;> omega
  have hP0 : 0 < P := by subst hP; split <;> omega
  have hPs : P + 16 < 2 ^ 64 := by subst hP; split <;> omega
  have hPd : P + 16 ≤ c ∨ c + 8 ≤ P := by subst hP; split <;> omega
  refine nu_scope_wf hw (by decide) ⟨fun b => if b = 0 then P else c, Examples.consistent_of rfl ?_ ?_⟩
    fun hw => ?_
  · intro b blk hb
    rcases b with _ | _ | _ | b <;>
      simp [Mem.alloc, Mem.update, Mem.empty, Mem.free, Mem.setBytes, freeAll] at hb <;> subst hb <;>
      simp [blockAlign] <;> omega
  · intro b b' blk blk' hne hb hb' ho ho'
    rcases b with _ | _ | _ | b <;> rcases b' with _ | _ | _ | b' <;>
      simp [Mem.alloc, Mem.update, Mem.empty, Mem.free, Mem.setBytes, freeAll] at hb hb' hne <;>
      subst hb hb' <;> simp [Mem.lifetimesOverlap] at ho ho' ⊢ <;> omega
  apply nu_seq
  refine nu_ptrToInt_fresh (off := 0) hw rfl rfl rfl rfl (by simp) fun e hve hw => ?_
  nu_auto
  refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) ?_
  nu_auto
  refine nu_store_blk hw rfl rfl rfl rfl (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) rfl fun hw => ?_
  refine nu_skipEnd_wf hw rfl rfl fun hw => ?_
  nu_auto
  refine nu_loop (b := false) rfl ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  nu_auto
  refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) ?_
  nu_auto
  refine nu_load_ints (ws := Mem.bytesOf (BitVec.ofNat 64 (c + 0))) hw (by decide) rfl rfl rfl (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) ?_ ?_
  · rw [show (((0 : Nat) : Int) + (BinOp.mul.eval 0 8).toInt).toNat = 0 by decide,
      show (((0 : Nat) : Int) + (BinOp.mul.eval (BinOp.add.eval 0 1) 8).toInt).toNat = 8 by decide,
      show (((0 : Nat) : Int) + BitVec.toInt (0 : BitVec 64)).toNat = 0 by decide,
      show Mem.Chunk.i64.size = 8 from rfl, getBytes_setBytes_le _ _ (Nat.le_refl 8)]
    simpa [Mem.bytesOf] using getBytes_setBytes _ 0 ((Mem.bytesOf (BitVec.ofNat 64 (c + 0))).map AByte.int)
  nu_auto
  refine nu_ptrAdd_blk (off := 0) rfl rfl rfl rfl (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) ?_
  nu_auto
  refine nu_load_ints (ws := Mem.bytesOf (BitVec.ofNat 64 (e + 0))) hw (by decide) rfl rfl rfl (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) (by simp [Mem.setBytes, BinOp.eval, Mem.Chunk.size]) ?_ ?_
  · rw [show (((0 : Nat) : Int) + (BinOp.mul.eval (BinOp.add.eval 0 1) 8).toInt).toNat = 8 by decide,
      show (((0 : Nat) : Int) + BitVec.toInt (8 : BitVec 64)).toNat = 8 by decide,
      show Mem.Chunk.i64.size = 8 from rfl]
    simpa [Mem.bytesOf] using getBytes_setBytes _ 8 ((Mem.bytesOf (BitVec.ofNat 64 (e + 0))).map AByte.int)
  nu_auto
  exact noUB_ret _ _ _ _ _ _ _ rfl (retsIn_of_mem (eq_eval_mem _ _))

/-- An execution of p16 with `a` at 8, the first `x` at 32 and the second
at `$a`. -/
local macro "p16_run " a:term : tactic => `(tactic| (
  apply term_of_ret
  · unfold start p16
    refine Examples.Star.silent (.scope (by decide) ⟨fun _ => 8, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.loopT rfl) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.scope (by decide) ⟨plXY 32, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 1 0) rfl ⟨_, rfl, rfl⟩
      (.blk (a := 32) rfl (by decide) (.mk (.fresh rfl rfl rfl (Examples.validAddr_of (fun b' blk' hne hb => by
        rcases b' with _ | _ | b'
        · simp [Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; rfl
        · exact absurd rfl hne
        · simp [Mem.alloc, Mem.update, Mem.empty] at hb) (by decide) (by decide)
        (by decide) (plXY 32) (Examples.consistent_of rfl (by place) (by place)) rfl)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipEnd ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipLoop ?_
    refine Examples.Star.silent (.loopT rfl) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.scope (by decide)
      ⟨fun b => if b = 0 then 8 else if b = 1 then 32 else $a, Examples.consistent_of rfl (by place) (by place)⟩) ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrToInt (p := .blk 2 0) rfl ⟨_, rfl, rfl⟩
      (.blk (a := $a) rfl (by decide) (.mk (.fresh rfl rfl rfl ⟨by decide, by decide, by decide,
        fun b' blk' a' hne hb ha hov => ?_, fun b => if b = 0 then 8 else if b = 1 then 32 else $a,
        Examples.consistent_of rfl (by place) (by place), rfl⟩) rfl))) ?_
    · -- `x` of the first iteration died before the second was born.
      by_cases h0 : b' = 0
      · subst h0; msimp_at hb; subst hb; simp at ha
      by_cases h1 : b' = 1
      · subst h1
        simp [freeAll, Mem.free, Mem.update, Mem.alloc, Mem.empty, Mem.setBytes] at hb
        subst hb
        simp [Mem.lifetimesOverlap, Mem.alloc, Mem.update, freeAll, Mem.free, Mem.empty, Mem.setBytes] at hov
      · have h2 : b' ≠ 2 := hne
        simp [freeAll, Mem.free, Mem.update, Mem.alloc, Mem.empty, Mem.setBytes, h0, h1, h2] at hb
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
    refine Examples.Star.silent .skipEnd ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.assign rfl) ?_
    refine Examples.Star.silent .skipLoop ?_
    refine Examples.Star.silent (.loopF rfl) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.int (by decide) (Examples.exposeFrags_noFrag (by decide)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent .seq ?_
    refine Examples.Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl
      (.int (by decide) (Examples.exposeFrags_noFrag (by decide)) rfl))) ?_
    refine Examples.Star.silent .skipSeq ?_
    exact .refl _
  · simp [evalExpr, Locals.set, BinOp.eval] <;> decide
  · all_dead))

set_option maxHeartbeats 1000000 in
theorem probe_p16_none : VerdictNone fm p16 1 [0] := by
  show (Behaves (PL fm p16) (start p16) (.term [.retOut 1]) ∧
        Behaves (PL fm p16) (start p16) (.term [.retOut 0]) ∧ Safe (PL fm p16) (start p16)) ∧
      ∀ tr, Behaves (PL fm p16) (start p16) (.term tr) → ∃ w ∈ [1, 0], tr = [.retOut w]
  refine ⟨⟨?_, ?_, (p16_noUB fm).safe⟩, fun _ hb => (p16_noUB fm).term hb⟩
  · p16_run 32
  · p16_run 40

end Probes

end VerifiedCC.Spike.WitnessProbes
