/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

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
  is still an `extCall`. `Linked.WF` is what linking checks. The string
  literals of the units go with them (`Linked.strs`): each unit's are
  its own objects, never merged with another unit's.
* **Closing** (`closedLTS`) replaces the environment by the rest of the
  process: the C runtime, which calls `main` once at startup (C11
  5.1.2.2.1) and turns its return into a call of `exit` with the value
  returned (5.1.2.2.3), and the external functions that remain (the C
  library), specified by their contracts (`EnvSpec`). Nothing else calls
  into the units (but the functions they call may call back, `atexit`
  handlers during `exit` among them), `exit` never returns (7.22.4.4p6),
  and the closing environment never breaks a contract: its responses are
  exactly those the contracts allow.

docs/C-SEMANTICS.md, *Linking*, *Closing*, *Startup*.
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast
open VerifiedCC.Sem

/-- Link two sets of translation units: the units of both, the first's
first. -/
def Linked.link (L₁ L₂ : Linked) : Linked := { target := L₁.target, units := L₁.units ++ L₂.units }

/-- States of the whole program: before startup, or running (until it
terminates, `.run .halted`), with the trace so far (`log`, which the
contracts see, as in `openLTS`). -/
inductive CState where
  | start (m : Mem)
  | run (s : State) (log : List Event)

/-- The type `void`. -/
def voidTy : QualType := .mk .void {} none

/-- The call of `exit` that returning `r` from `main` is (C11 5.1.2.2.3),
pending: the environment does its exit processing (`atexit` handlers,
which may call back into the units, and flushing, 7.22.4.4p2–5) as the
contract of `exit` specifies, and terminates the process. It never
returns, so the caller recorded is never resumed. -/
def exitFrame (r : AbiVal) (a : Act) : Frame := .pending "exit" [r] [] voidTy (.hole []) .discard .stop a

/-- The function `main` of the linked units, of the slice's hosted form
`int main(void)` (C11 5.1.2.2.1; `int main() { ... }` is equivalent, so
the definition may lack a prototype): no parameters, not variadic, and
returning `int`, whose value `exit` receives (5.1.2.2.3). A `main` of
another type (`int *main(void)`) is not booted: its form is
implementation-defined (5.1.2.2.1p1), and outside the supported domain.
Open translation units are not restricted: a function named `main` is an
ordinary function there. -/
def MainDef (L : Linked) (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) : Prop :=
  ∃ b blk, L.blockOf ⟨none, "main"⟩ = some b ∧ m.blocks b = some blk ∧
    blk.kind = .function (some u) "main" ∧ L.funDefIn u "main" = some (d, body) ∧ body.params = #[] ∧
    d.type.ret.ty = .int .int ∧ d.type.variadic = false

/-- The steps of the closed program. -/
inductive CStep (L : Linked) (E : EnvSpec) : CState → Option Event → CState → Prop
  /-- Program startup: the runtime calls `main` (C11 5.1.2.2.1), once the
  static objects are initialised (5.1.2p1). -/
  | boot {m u d body} : StartupOK L m → MainDef L m u d body →
      CStep L E (.start m) none (.run (.stmt body.body (.endBlock [] .stop) (Act.start u d body) [] m) [])
  /-- A static initialiser that is undefined (`StartupOK`: an address
  outside its object, C11 6.5.6p8, or an undefined operation in the
  typed initialiser, 6.6p9): undefined from startup. -/
  | bootUB {m} : ¬ StartupOK L m → CStep L E (.start m) none (.run .wrong [])
  /-- A step of the open semantics that the closing environment makes or
  allows: anything but a contract violation, a call into the units when
  no external call is pending, a return from `exit` (C11 7.22.4.4p6), or
  the return of `main`. -/
  | step {s log l s'} : Step L E log s l s' → s' ≠ .envWrong →
      (∀ f args ops m, l = some (.callIn f args ops) → s ≠ .wait [] m) →
      (∀ r ops args hist rt e c k a stk m, l = some (.extRet r ops) →
        s ≠ .wait (.pending "exit" args hist rt e c k a :: stk) m) →
      (∀ r m, l = some (.retOut r) → s' ≠ .wait [] m) →
      CStep L E (.run s log) l (.run s' (log ++ l.toList))
  /-- Returning `r` from `main` is calling `exit` with it (C11 5.1.2.2.3),
  with the value `v` returned, checked against the precondition of the
  contract of `exit` as an explicit call is: the event of that call,
  after which the environment has control during
  `exit` (`exitFrame`). The process terminates when the environment ends
  it (`Step.exit`), after the exit processing. -/
  | mainRet {v k a m₀ log r m} : Step L E log (.ret v k a [] m₀) (some (.retOut (some r))) (.wait [] m) →
      (E.contract "exit").pre log [v] m.envView →
      CStep L E (.run (.ret v k a [] m₀) log) (some (.extCall "exit" [r]))
        (.run (.wait [exitFrame r a] m) (log ++ [.extCall "exit" [r]]))
  /-- The call of `exit` that returning from `main` is violates the
  precondition of `exit`'s contract: undefined, as the explicit call
  would be (`CallStep.external`, `Step.callUB`). -/
  | mainRetUB {v k a m₀ log r m} : Step L E log (.ret v k a [] m₀) (some (.retOut (some r))) (.wait [] m) →
      ¬ (E.contract "exit").pre log [v] m.envView → CStep L E (.run (.ret v k a [] m₀) log) none (.run .wrong log)

/-- The whole-program semantics of linked units `L`, closed by the
library contracts `E`. -/
def closedLTS (L : Linked) (E : EnvSpec) : LTS CState Event where
  step := CStep L E
  final := fun | .run .halted _ => True | _ => False
  ub := fun | .run .wrong _ => True | _ => False
  trap := fun | .run .trapped _ => True | _ => False

/-- The initial states of the whole program: a startup memory of linked
units that link (`Linked.WF`). -/
def closedInit (L : Linked) (s : CState) : Prop := L.WF ∧ ∃ m, InitMem L m ∧ s = .start m

end VerifiedCC.C
