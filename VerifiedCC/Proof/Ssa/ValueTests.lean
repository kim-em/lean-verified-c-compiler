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
* `vf`: `x := 2`, then `y := x + 1`, then a return of `y`. The
  value lemma's hypotheses hold of the equation (`vf_eqn`, `vf_scope`),
  so at every reachable point of an activation of `vf` after it in its
  block, `x + 1` evaluates to `y`'s value (`vf_value`).
* The exclusions: an equation reading a slot's address is none
  (`noSlot`), nor is one with a floating destination or operand.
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

def vf : Func := fn 0 [(0, blk [] [.op (.set x (c 2)), .op (.set y e1)] (.ret (some ⟨.cint, .temp y⟩)))]

theorem vf_eqn : Eqn vf y e1 0 1 where
  site := ⟨_, rfl, rfl⟩
  nf := rfl
  ops z hz := by
    simp only [e1, tx, c, exprVars, List.append_nil, List.mem_singleton] at hz
    subst hz; rfl
  noSlot := rfl

theorem vf_scope {i : Nat} (hi : 1 < i) : Scope vf 0 1 0 i := .inl ⟨rfl, hi⟩

/-- **The value lemma on `vf`**: in units in `Cfg.SsaInt`, at every
reachable point of an activation of `vf` in its block 0 after the
equation `y := x + 1`, `x + 1` evaluates to `y`'s value. -/
theorem vf_value {gs : List Cfg.Unit} (hgs : ∀ g ∈ gs, SsaInt g) {E : C.EnvSpec} {m₀ : C.Mem}
    {tr : List C.Event} {body : List Inst} {term : Term} {a : Act} {stk : List Frame} {m : C.Mem}
    {log : List C.Event} (h : Sem.Star (lts gs E) (.wait [] m₀, []) tr (.run body term a stk m, log))
    (hf : a.fn = vf) :
    ∃ l i b, a.fn.block l = some b ∧ body = b.body.drop i ∧
      (l = 0 → 1 < i → e1.eval (a.ctx gs) a.temps = some (a.temps ⟨.cint, y⟩)) := by
  obtain ⟨l, i, b, hb, hbody, -, -, hH⟩ := ssa_value hgs h
  refine ⟨l, i, b, hb, hbody, fun hl hi => ?_⟩
  subst hl
  exact hH .cint y e1 0 1 (hf ▸ vf_eqn) (hf ▸ vf_scope hi)

/- The exclusions. -/
#guard !noSlot (.slot 0 : Expr .ptr)
#guard noSlot e1
#guard Cfg.check (unitOf floatTwice)

/-- An equation's destination is not floating. -/
example {t : Sty} {z : Temp t} {e : Expr t} {l : IR.Label} {j : Nat} (h : Eqn vf z e l j) : t.isFlt = false := h.nf

end VerifiedCC.Proof.Ssa.ValueTests
