/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.Step

/-!
# Linking and closing: the whole-program semantics

PLAN.md, *Open semantics*: the whole-program semantics is linking plus
closing.

* **Linking** (`Linked.link`) puts the translation units of two linked
  programs together. Symbol resolution (`Linked.resolve`) then makes every
  symbol with external linkage defined by one unit denote that unit's
  block in every unit, so a call from one unit to a function another
  defines finds a function block of the units, and `CallStep.internal`
  runs it: no event, nothing shared. A call to a function no unit defines
  is still an `extCall`. `Linked.WF` is what linking checks.
* **Closing** (`closedLTS`) replaces the environment by the rest of the
  process: the C runtime, which calls `main` once at startup (C11
  5.1.2.2.1) and turns its return into `exit` (5.1.2.2.3), and the
  external functions that remain (the C library), specified by their
  contracts (`EnvSpec`). Nothing else calls into the units, and the
  closing environment never breaks a contract: its responses are exactly
  those the contracts allow.

docs/C-SEMANTICS.md, *Linking*, *Closing*, *Startup*.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Sem

/-- Link two sets of translation units: the units of both, the first's
first. -/
def Linked.link (L₁ L₂ : Linked) : Linked := { target := L₁.target, units := L₁.units ++ L₂.units }

/-- States of the whole program: before startup, running, or terminated
by returning from `main`. -/
inductive CState where
  | start (m : Mem)
  | run (s : State)
  | done

/-- The function `main` of the linked units, with no parameters (the
slice's `int main(void)`; C11 5.1.2.2.1). -/
def MainDef (L : Linked) (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) : Prop :=
  ∃ b blk, L.blockOf ⟨none, "main"⟩ = some b ∧ m.blocks b = some blk ∧
    blk.kind = .function (some u) "main" ∧ L.funDefIn u "main" = some (d, body) ∧ body.params = #[]

/-- The steps of the closed program. -/
inductive CStep (L : Linked) (E : EnvSpec) : CState → Option Event → CState → Prop
  /-- Program startup: the runtime calls `main` (C11 5.1.2.2.1). -/
  | boot {m u d body} : MainDef L m u d body →
      CStep L E (.start m) none (.run (.stmt body.body (.endBlock [] .stop) (Act.start u d body) [] m))
  /-- A step of the open semantics that the closing environment makes or
  allows: anything but a contract violation, a call into the units when
  no external call is pending, or the return of `main`. -/
  | step {s l s'} : Step L E s l s' → s' ≠ .envWrong →
      (∀ f args ops m, l = some (.callIn f args ops) → s ≠ .wait [] m) →
      (∀ r m, l = some (.retOut r) → s' ≠ .wait [] m) →
      CStep L E (.run s) l (.run s')
  /-- Returning `v` from `main` is `exit(v)` (C11 5.1.2.2.3). -/
  | mainRet {s s' m} {v : BitVec 32} : Step L E s (some (.retOut (some (.mk 32 v)))) s' → s' = .wait [] m →
      CStep L E (.run s) (some (.exit v)) .done

/-- The whole-program semantics of linked units `L`, closed by the
library contracts `E`. -/
def closedLTS (L : Linked) (E : EnvSpec) : LTS CState Event where
  step := CStep L E
  final := fun | .done => True | .run .halted => True | _ => False
  ub := fun | .run .wrong => True | _ => False

/-- The initial states of the whole program: a startup memory of linked
units that link (`Linked.WF`). -/
def closedInit (L : Linked) (s : CState) : Prop := L.WF ∧ ∃ m, InitMem L m ∧ s = .start m

end VerifiedCC.C
