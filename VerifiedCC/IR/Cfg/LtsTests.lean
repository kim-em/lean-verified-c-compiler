/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Lts

/-!
# Tests of `Cfg.lts`, independent of any proof

`Cfg.lts` is `Cfg.ltsWith` at the shared instruction rules
(`IR.instrSem`). `scripts/mutation_check.py` checks that the test rejects
its mutation (docs/design/MUTATIONS.md, *Milestone 3, lane B*):

* `lts_set_step` (`Cfg.lts`: an instruction steps by lane A's rules).
-/

namespace VerifiedCC.IR.Cfg.LtsTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.C

def fn0 : Func := { name := ⟨"f", false⟩, sig := { params := [], ret := none }, slots := [], params := [], entry := 0, blocks := [] }

def act0 : Act := { unit := 0, fn := fn0, slots := fun _ => none, live := [], temps := Temps.init }

def x0 : Temp .cint := ⟨0⟩

/-- `x0 := 1` steps by the shared rules (`InstrStep.set`, `Expr.eval`). -/
theorem lts_set_step (E : EnvSpec) (m : Mem) :
    ∃ a', (lts [] E).step (.run [.op (.set x0 (.const (s := true) (w := .b32) 1))] (.ret none) act0 [] m, [])
      none (.run [] (.ret none) a' [] m, []) ∧ a'.temps ⟨_, x0⟩ = .int 1 :=
  ⟨_, ⟨.op rfl rfl (InstrStep.set rfl), rfl⟩, by simp [Temps.set]; rfl⟩

end VerifiedCC.IR.Cfg.LtsTests
