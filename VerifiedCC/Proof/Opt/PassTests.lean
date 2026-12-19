/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the pass framework

docs/design/OPT.md, section 2.3, *Reporting*, and F6. Test passes only:
none is in the schedule (`Opt.schedule`, empty until M1).

* `refusing` refuses its candidate on every function (a fallback) and
  `idle` finds nothing to do: each returns its input, and `Pass.apply`
  counts one outcome per function, of the right kind.
* `runPasses` runs passes in order and reports each one's counts, in
  that order; `passesAt` keeps the passes of a level, in order.
* Both test passes meet the contract (`refusing_correct`,
  `idle_correct`): a pass that keeps its input does, so the contract is
  satisfiable as stated.
* With the empty schedule, the middle end at every level is `middle`,
  and a compiled unit carries no counts at any level.
-/

namespace VerifiedCC.Proof.Opt.PassTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-- Refuses every candidate: a fallback on every function. -/
def refusing : Pass where
  name := "refusing"
  prep g := { unit := g }
  run _ _ := .fallback
  needsSsa := false
  levels := [.O1, .O2, .O3, .Os, .Og]

/-- Finds nothing to do. -/
def idle : Pass where
  name := "idle"
  prep g := { unit := g }
  run _ _ := .noChange
  needsSsa := false
  levels := [.O2]

/-- A unit of three functions, through the middle end. -/
def unit3 : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.parse "int f(int x) { return x + 1; }\nint g(int y) { if (y) return 2; return 3; }\nvoid h(void) { }\n" with
  | .ok p => match lower p with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

#guard unit3.funcs.length == 3

-- One outcome per function, of the pass's kind.
#guard (refusing.apply unit3).2 == ("refusing", 0, 0, 3)
#guard (idle.apply unit3).2 == ("idle", 0, 3, 0)

-- In order, each pass's counts.
#guard (runPasses [refusing, idle] unit3).2 == [("refusing", 0, 0, 3), ("idle", 0, 3, 0)]
#guard (runPasses [idle, refusing] unit3).2 == [("idle", 0, 3, 0), ("refusing", 0, 0, 3)]

-- A level runs its own passes, in the schedule's order.
#guard (passesAt [refusing, idle] .O0).map (·.name) == []
#guard (passesAt [refusing, idle] .O1).map (·.name) == ["refusing"]
#guard (passesAt [refusing, idle] .O2).map (·.name) == ["refusing", "idle"]

-- The schedule is empty: no counts at any level.
#guard [OptLevel.O0, .O1, .O2, .O3, .Os, .Og].all fun l => (Opt.run { unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := l } unit3).2.isEmpty

/-- A pass whose every result keeps the input leaves the unit as it is. -/
theorem unit_of_keeps {P : Pass} (h : ∀ g f, P.func g f = f) (g : Cfg.Unit) : P.unit g = g := by
  have : g.funcs.map (P.func g) = g.funcs := by
    conv => rhs; rw [← List.map_id g.funcs]
    exact List.map_congr_left fun f _ => h g f
  simp only [Pass.unit, this]

theorem some_of_keeps {P : Pass} (h : ∀ g f, P.func g f = f) {gs gs' : List Cfg.Unit}
    (hs : P.Some gs gs') : gs' = gs := by
  induction hs with
  | nil => rfl
  | keep _ ih => rw [ih]
  | apply _ ih => rw [ih, unit_of_keeps h]

/-- **A pass that keeps its input meets the contract.** -/
theorem correct_of_keeps {P : Pass} (h : ∀ g f, P.func g f = f) (hs : P.needsSsa = false) : P.Correct where
  header g f := by rw [h]
  pre g hg := by rw [unit_of_keeps h]; exact hg
  refs g k hk := by rw [unit_of_keeps h] at hk; exact hk
  imports g k hk := by rw [unit_of_keeps h]; exact hk
  noSsa := hs
  correct gs gs' E m₀ _ _ hsome := by
    rw [some_of_keeps h hsome]
    exact Opt.Refines.refl _ _ _

theorem refusing_correct : refusing.Correct := correct_of_keeps (fun _ _ => rfl) rfl
theorem idle_correct : idle.Correct := correct_of_keeps (fun _ _ => rfl) rfl

/-- The schedule's guarantee holds of the test passes. -/
example (us : List (Opts × Cfg.Unit)) (E : C.EnvSpec) (m₀ : C.Mem)
    (hpre : ∀ p ∈ us, Pre p.2) (hst : Start (us.map (·.2)) m₀) :
    Sem.Refines (Cfg.lts (us.map fun p => runOn [refusing, idle] p.1 p.2) E) (.wait [] m₀, [])
      (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, []) :=
  (runOn_refines [refusing, idle] (by simp [refusing_correct, idle_correct]) us E m₀ hpre hst).2.1

/-- With the empty schedule the middle end at every level is `middle`. -/
example (o : Opts) (lc : Lc.Unit) : middleAt o lc = middle lc := rfl

end VerifiedCC.Proof.Opt.PassTests
