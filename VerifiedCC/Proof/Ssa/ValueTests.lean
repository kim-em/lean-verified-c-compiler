/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Value
import VerifiedCC.Compile.SsaTests

/-!
# Tests of `Cfg.SsaInt` and the SSA value lemma (M2)

docs/design/OPT.md, section 2.3.

* `floatTwice` (`Compile/SsaTests.lean`), whose floating temporary is
  defined twice, is not in SSA form after construction (`Ssa.check`
  refuses it there), but its non-floating temporaries are
  (`floatTwice_ssaInt`, by `Ssa.construct_ssaInt`, with no `FloatSsa`
  premise), and `Cfg.check` accepts the unit.
* `vf`: `x := 2`, then `y := x + 1`, then a return of `y`. The value
  lemma's hypotheses hold of the equation (`vf_eqn`, `vf_scope`); from
  an execution at `vf`'s entry the two assignments run, the execution's
  point is `(0, 2)`, and there `x + 1` evaluates to `y`'s value, 3
  (`vf_run`).
* `vg`: an equation in the entry, in scope in another block it
  dominates (`vg_scope`).
* The exclusions: no equation has a floating destination, reads a
  floating temporary (a floating constant is allowed) or a slot's
  address.
-/

namespace VerifiedCC.Proof.Ssa.ValueTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.SsaTests

/-- `floatTwice`'s non-floating temporaries are in SSA form after
construction, from `Cfg.Ok` alone (which `Cfg.check` accepts,
`#guard Cfg.checkFunc floatTwice` in `Compile/SsaTests.lean`; the
checker's hash sets do not reduce in the kernel). -/
theorem floatTwice_ssaInt (hok : Cfg.Ok (unitOf floatTwice)) : Cfg.SsaInt (Compile.ssa (unitOf floatTwice)) :=
  construct_ssaInt hok fun f hf lb hlb => by
    simp only [unitOf, List.mem_singleton] at hf
    subst hf
    simp only [floatTwice, fn, List.mem_cons, List.not_mem_nil, or_false] at hlb
    rcases hlb with rfl | rfl <;> exact List.nodup_nil

/-- `x + 1`. -/
def e1 : Expr .cint := .bin .add tx (c 1)

def vfBody : List Inst := [.op (.set x (c 2)), .op (.set y e1)]
def vfTerm : Term := .ret (some ⟨.cint, .temp y⟩)
def vf : Func := fn 0 [(0, blk [] vfBody vfTerm)]

theorem vf_eqn : Eqn vf y e1 0 1 where
  site := ⟨_, rfl, rfl⟩
  nf := rfl
  ops z hz := by
    simp only [e1, tx, c, exprVars, List.append_nil, List.mem_singleton] at hz
    subst hz; rfl
  noSlot := rfl

theorem vf_scope {i : Nat} (hi : 1 < i) : Scope vf 0 1 0 i := .inl ⟨rfl, hi⟩

/-- **The value lemma on a run of `vf`**: from an execution at `vf`'s
entry, the two assignments run (`Step.op`), the execution's point is
`(0, 2)` (`adv`), and there the value lemma gives `x + 1`'s value as
`y`'s, which is 3. -/
theorem vf_run {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem} {a : Act}
    {stk : List Frame} {m : C.Mem} {log : List C.Event} {ps : List Pt} (hf : a.fn = vf)
    (ht : Track gs E m₀ (.run vfBody vfTerm a stk m, log) ((0, 0) :: ps)) :
    ∃ a₂ : Act, Track gs E m₀ (.run [] vfTerm a₂ stk m, log) ((0, 2) :: ps) ∧
      a₂.temps ⟨.cint, y⟩ = .int 3 ∧ e1.eval (a₂.ctx gs) a₂.temps = some (a₂.temps ⟨.cint, y⟩) := by
  let a₁ : Act := { a with temps := a.temps.set ⟨.cint, x⟩ (.int 2) }
  let a₂ : Act := { a₁ with temps := a₁.temps.set ⟨.cint, y⟩ (.int 3) }
  have h₁ : (c 2).eval (a.ctx gs) a.temps = some (.int 2) := rfl
  have h₂ : e1.eval (a₁.ctx gs) a₁.temps = some (.int 3) := by
    simp only [e1, tx, c, Expr.eval, a₁, Temps.set]
    rfl
  have s₁ : (lts gs E).step (.run vfBody vfTerm a stk m, log) none (.run [.op (.set y e1)] vfTerm a₁ stk m, log) :=
    ⟨Step.op rfl rfl (InstrStep.set h₁), by simp⟩
  have t₁ := Track.step ht s₁
  simp only [adv, vfBody, ite_true] at t₁
  have s₂ : (lts gs E).step (.run [.op (.set y e1)] vfTerm a₁ stk m, log) none (.run [] vfTerm a₂ stk m, log) :=
    ⟨Step.op rfl rfl (InstrStep.set h₂), by simp⟩
  have t₂ := Track.step t₁ s₂
  simp only [adv, ite_true] at t₂
  refine ⟨a₂, t₂, by simp [a₂, Temps.set], ?_⟩
  obtain ⟨-, -, -, -, -, -, hH⟩ := ssa_value_at hgs t₂
  have hf₂ : a₂.fn = vf := hf
  exact hH .cint y e1 0 1 (hf₂ ▸ vf_eqn) (hf₂ ▸ vf_scope (by decide))

/-- Across blocks: `x := 2` in the entry, which dominates block 1. -/
def vg : Func := fn 0 [(0, blk [] [.op (.set x (c 2))] (go 1)), (1, blk [] [] vfTerm)]

theorem path_start {f : Func} {l₀ : IR.Label} : ∀ {ls : List IR.Label} {l : IR.Label}, Path f l₀ ls l → l₀ ∈ ls
  | _, _, .refl => List.mem_singleton_self _
  | _, _, .step h _ => List.mem_cons_of_mem _ (path_start h)

theorem vg_eqn : Eqn vg x (c 2) 0 0 := ⟨⟨_, rfl, rfl⟩, rfl, fun _ h => by simp [c, exprVars] at h, rfl⟩

/-- The distinct-block case of `Scope`: the entry dominates block 1. -/
theorem vg_scope : Scope vg 0 0 1 0 := .inr ⟨by decide, fun _ h => path_start h⟩

/-! ### The exclusions -/

/-- A floating destination: `fx := 0.0`. -/
def fz : Expr (.flt .f64) := .fconst 0

/-- An integer destination reading a floating temporary, and one
converting a floating constant. -/
def vh : Func := fn 0 [(0, blk [] [.op (.set fx fz), .op (.set y (.ftoi (.temp fx))), .op (.set y (.ftoi fz))] vfTerm)]

/-- No equation has a floating destination. -/
example : ¬ Eqn vh fx fz 0 0 := fun h => absurd h.nf (by decide)

/-- No equation reads a floating temporary. -/
example : ¬ Eqn vh y (.ftoi (.temp fx)) 0 1 := fun h => absurd (h.ops ⟨.flt .f64, fx⟩ (by simp [exprVars])) (by decide)

/-- A floating constant operand is allowed. -/
example : Eqn vh y (.ftoi fz) 0 2 := ⟨⟨_, rfl, rfl⟩, rfl, fun _ h => by simp [fz, exprVars] at h, rfl⟩

/-- No equation reads a slot's address. -/
example : ¬ Eqn (fn 0 [(0, blk [] [.op (.set (⟨5⟩ : Temp .ptr) (.slot 0))] vfTerm)]) (⟨5⟩ : Temp .ptr) (.slot 0) 0 0 :=
  fun h => absurd h.noSlot (by decide)

#guard !noSlot (.slot 0 : Expr .ptr)
#guard noSlot e1
#guard Cfg.check (unitOf floatTwice)

end VerifiedCC.Proof.Ssa.ValueTests
