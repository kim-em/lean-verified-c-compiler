/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.Args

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
  5.1.2.2.1), with the program's arguments if it takes them (`ArgsMem`,
  `mainArgs`; the arguments are part of the start state), and turns its
  return into a call of `exit` with the value returned (5.1.2.2.3), and the external functions that remain (the C
  library), specified by their contracts (`EnvSpec`). Nothing else calls
  into the units (but the functions they call may call back, `atexit`
  handlers during `exit` among them, and so may an `asm` block with
  `asmMemory`, as its contract allows), `exit` never returns (7.22.4.4p6),
  and the closing environment never breaks a contract: its responses are
  exactly those the contracts allow.

docs/C-SEMANTICS.md, *Linking*, *Closing*, *Startup*, *The program's
arguments*.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Sem

/-- Link two sets of translation units: the units of both, the first's
first, each with its own profile. -/
def Linked.link (L₁ L₂ : Linked) : Linked :=
  { target := L₁.target, units := L₁.units ++ L₂.units,
    profile := fun u => if u < L₁.units.length then L₁.profile u else L₂.profile (u - L₁.units.length) }

/-- States of the whole program: before startup, with the startup
memory and the program's arguments the host environment supplies
(C17 5.1.2.2.1p2), or running (until it terminates, `.run .halted`),
with the trace so far (`log`, which the contracts see, as in
`openLTS`). -/
inductive CState where
  | start (m : Mem) (args : ProgArgs)
  | run (s : State) (log : List Event)

/-- The type `void`. -/
def voidTy : QualType := .mk .void {} none

/-- The call of `exit` that returning `r` from `main` is (C11 5.1.2.2.3),
pending: the environment does its exit processing (`atexit` handlers,
which may call back into the units, and flushing, 7.22.4.4p2–5) as the
contract of `exit` specifies, and terminates the process. It never
returns, so the caller recorded is never resumed. -/
def exitFrame (r : AbiVal) (a : Act) : Frame := .pending "exit" [r] [] voidTy (.hole []) .discard .stop a

/-- The function `main` of the linked units, of one of the two hosted
forms of C17 5.1.2.2.1p1: `int main(void)` (`int main() { ... }` is
equivalent, so the definition may lack a prototype), with no parameters,
or `int main(int argc, char *argv[])` or equivalent (`ArgvParams`); not
variadic, and returning `int`, whose value `exit` receives (5.1.2.2.3). A
`main` of another type (`int *main(void)`, or with a third parameter
`char **envp`, a common extension, J.5.1) is not booted: its form is
implementation-defined (5.1.2.2.1p1), and outside the supported domain.
Open translation units are not restricted: a function named `main` is an
ordinary function there. -/
def MainDef (L : Linked) (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) : Prop :=
  ∃ b blk, L.blockOf ⟨none, "main"⟩ = some b ∧ m.blocks b = some blk ∧
    blk.kind = .function (some u) "main" ∧ L.funDefIn u "main" = some (d, body) ∧
    (body.params = #[] ∨ ArgvParams body.params) ∧
    d.type.ret.ty = .int .int ∧ d.type.variadic = false

/-- The arguments the runtime passes to `main` (C17 5.1.2.2.1p2): none
to `int main(void)`; to `int main(int argc, char *argv[])`, `argc`, the
number of arguments, and `argv`, a pointer to the first element of the
array of pointers to them (`ArgsMem`, whose block is `argv`). -/
def mainArgs (body : FunctionBody) (args : ProgArgs) (argv : BlockId) : List Val :=
  if body.params.isEmpty then [] else [.int args.length, .ptr (.blk argv 0 .whole)]

/-- **The placement-free shape of the return of `v` from `main`**
(#1132, as `ExtPrepShape` for a call): the conversion of the value
(`ToAbiRet`) and the sharing (`ExposeClosure`) with some addresses
recorded (`Mem.withAddrs`) that could be a placement but for the bound
on the placement as a whole (`Mem.ShapeAddrs`; each block's own fit,
`Block.Fits`, and its recorded address still checked). It is checked after the open refusal
(`Step.retOutRefused`, whose shape takes any addresses), which may hold
where this fails (a block too large for the bound has addresses past it
but no placement). A refused return without it (so refused, or one
refused by another rule, such as `Step.retOutMemMissingRefused`) is not
judged at the completions (`CStep.mainRetCompUB`): it stays refused. -/
def ExitShape (L : Linked) (v : Val) (k : Cont) (a : Act) (m₀ : Mem) : Prop :=
  ∃ f m₁ r m₂, m₀.ShapeAddrs f ∧ ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m₀.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r ∧
    (m₁.freeAll k.scopes).ExposeClosure [v] m₂

/-- **The precondition of `exit`'s contract holds at some completion**
at the return of `v` from `main` (#1132, as `ExtPreSome` for a call):
at some shape of the return's preparation (`ExitShape`: the conversion
and the sharing with some addresses recorded, `Mem.withAddrs`, that
could be a placement, `Mem.ShapeAddrs`), with the value as
`Mem.argView` presents it there and some completion of the shared view
(`Mem.viewCompletion`, which agrees with the shared view of the memory
after sharing on every resolved byte). A return from `main` refused for
want of a placement (`Step.retOutRefused`) is the refusal where this
holds (`CStep.step`) and undefined where it does not
(`CStep.mainRetCompUB`), at a return with a shape (`ExitShape`). -/
def ExitPreSome (L : Linked) (E : EnvSpec) (log : List Event) (v : Val) (k : Cont) (a : Act) (m₀ : Mem) : Prop :=
  ∃ f m₁ r m₂ c, m₀.ShapeAddrs f ∧ ToAbiRet L (L.comps a.unit) (L.enums a.unit) (m₀.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r ∧
    (m₁.freeAll k.scopes).ExposeClosure [v] m₂ ∧
    (E.contract "exit").pre (L.profile a.unit).std (Event.eraseLog (m₂.histView log)) [m₂.argView v]
      (m₂.viewCompletion c)

/-- The steps of the closed program. -/
inductive CStep (L : Linked) (E : EnvSpec) : CState → Option Event → CState → Prop
  /-- Program startup: the runtime calls `main` (C11 5.1.2.2.1), once the
  static objects are initialised (5.1.2p1; their initialisers checked in
  the memory with the arguments, `StartupOK`), the program's arguments are
  in memory (`ArgsMem`, at addresses the environment chooses), and the
  parameters of `main`, if any, are bound to `argc` and `argv`
  (`mainArgs`; automatic objects of `main`, freed when it returns, as
  any function's). A `volatile` parameter is initialised by a volatile
  write, an event, before the body runs (`volEntry`, as for a call,
  `CallStep.internalVol`). -/
  | boot {m args u d body m₁ argv a m₂ bs} : ArgsMem m args m₁ argv → StartupOK L m₁ → MainDef L m u d body →
      BindParams L (Act.start u d body) m₁ body.params.toList (mainArgs body args argv) a m₂ bs →
      CStep L E (.start m args) none
        (.run (.stmt (if hasVolParam body then volEntry body else body.body) (.endBlock bs .stop) a [] m₂) [])
  /-- `main`'s parameters once the arguments are in memory: see
  `BindParams` (explicit restriction, as for `Step.callInUB`; issue #309;
  the full boot witness is #350). -/
  | bootParamsUB {m args u d body m₁ argv} : ArgsMem m args m₁ argv → StartupOK L m₁ → MainDef L m u d body →
      (¬ ∃ a m₂ bs, BindParams L (Act.start u d body) m₁ body.params.toList (mainArgs body args argv) a m₂ bs) →
      CStep L E (.start m args) none (.run .wrong [])
  /-- A static initialiser that is undefined (`StartupOK`: an address
  outside its object, C11 6.5.6p8, or an undefined operation in the
  typed initialiser, 6.6p9): undefined from startup. It is checked in the
  memory with the arguments in place, as `boot` checks it: the arguments'
  objects constrain the placements an undefined initialiser may need
  (`RedUB.placed`), so both rules see the same placements. -/
  | bootUB {m args m₁ argv} : ArgsMem m args m₁ argv → ¬ StartupOK L m₁ →
      CStep L E (.start m args) none (.run .wrong [])
  /-- A step of the open semantics that the closing environment makes or
  allows: anything but a contract violation, a call into the units when
  nothing is pending (`.wait []`: no external call and no `asm` block; a
  callback during either is a step the open semantics already allows,
  by the contract and, for a block, its permissions, `asmRespOK`), a return
  from `exit` (C11 7.22.4.4p6), or the return of the initial call of
  `main` (a `retOut` to `.wait []`, which `mainRet` makes a call of
  `exit`, C11 5.1.2.2.3, or `mainRetUB` undefined when it violates the
  precondition of `exit`'s contract; a return from a later call of `main`, a
  callback during an external call or a block, is forwarded). The
  placement refusal of that return (`Step.retOutRefused`) is forwarded
  only where the precondition of `exit`'s contract holds at some
  completion (`ExitPreSome`; otherwise `mainRetCompUB`), or where the
  return has no placement-free shape (`ExitShape`). -/
  | step {s log l s'} : Step L E log s l s' → s' ≠ .envWrong →
      (∀ f args ops lo top m, l = some (.callIn f args ops lo top) → s ≠ .wait [] m) →
      (∀ r ops args hist rt e c k a stk m, l = some (.extRet r ops) →
        s ≠ .wait (.pending "exit" args hist rt e c k a :: stk) m) →
      (∀ r sn m, l = some (.retOut r sn) → s' ≠ .wait [] m) →
      (∀ v k a m₀, s = .ret v k a [] m₀ → s' = .refused → ExitShape L v k a m₀ → ExitPreSome L E log v k a m₀) →
      CStep L E (.run s log) l (.run s' (log ++ l.toList))
  /-- Returning `r` from `main` is calling `exit` with it (C11 5.1.2.2.3),
  with the value `v` returned, checked against the precondition of the
  contract of `exit` as an explicit call is: the event of that call,
  after which the environment has control during
  `exit` (`exitFrame`). The process terminates when the environment ends
  it (`Step.exit`), after the exit processing. The call's layout witness
  `sp` is any, as for an explicit call (`CallStep.external`): the closed
  machine's return from `main` carries no stack pointer, and the ABI
  relation leaves the witness free there (`Abi.AbiMatch`'s `mainExit`
  case). The memory `m` is the one before the return's mask is recorded
  (`Mem.recordRet`): the call of `exit` replaces the `retOut` in the
  trace, so the mask is dropped with it, and the masks stay in step with
  the trace's returns (`Mem.histView`). The views at the last handoffs
  (`Mem.handoffViews`, #699) are as after the return and the call: the
  return replaces the top-level caller's view with the memory's (as
  `Mem.recordRet` does), and the call of `exit` pushes the memory's view
  as its own (as `Mem.pushView` does for a call out). -/
  | mainRet {v k a m₀ log r sn sp} {m : Mem} : Step L E log (.ret v k a [] m₀) (some (.retOut (some r) sn)) (.wait [] m.recordRet) →
      (E.contract "exit").pre (L.profile a.unit).std (Event.eraseLog (m.histView log)) [m.argView v] m.sharedView →
      CStep L E (.run (.ret v k a [] m₀) log) (some (.extCall "exit" [r] sp))
        (.run (.wait [exitFrame r a] { m with handoffViews := m.sharedView :: m.sharedView :: m.handoffViews.tail })
          (log ++ [.extCall "exit" [r] sp]))
  /-- The call of `exit` that returning from `main` is violates the
  precondition of `exit`'s contract: undefined, as the explicit call
  would be (`Step.callPreUB`). -/
  | mainRetUB {v k a m₀ log r sn} {m : Mem} : Step L E log (.ret v k a [] m₀) (some (.retOut (some r) sn)) (.wait [] m.recordRet) →
      ¬ (E.contract "exit").pre (L.profile a.unit).std (Event.eraseLog (m.histView log)) [m.argView v] m.sharedView → CStep L E (.run (.ret v k a [] m₀) log) none (.run .wrong log)
  /-- The return from `main` is refused silently (any refusal of the
  open steps: for a booted `main`, `Step.retOutRefused`, for want of a
  placement; a synthetic memory-result return can give
  `Step.retOutMemRefused` too) and the precondition of `exit`'s contract fails
  at every completion of the view at every shape (`ExitPreSome` does not
  hold; #1132), where the return has a shape (`ExitShape`): undefined,
  by the check analogous to an explicit call's (`Step.callPreCompUB`),
  judged at the view after the return, with `main`'s scopes freed
  (`Mem.freeAll`), where an explicit `exit` inside `main` would still
  see its automatic objects live (C17 5.1.2.2.3p1). -/
  | mainRetCompUB {v k a m₀ log} : Step L E log (.ret v k a [] m₀) none .refused → ExitShape L v k a m₀ →
      ¬ ExitPreSome L E log v k a m₀ →
      CStep L E (.run (.ret v k a [] m₀) log) none (.run .wrong log)

/-- The whole-program semantics of linked units `L`, closed by the
library contracts `E`. -/
def closedLTS (L : Linked) (E : EnvSpec) : LTS CState Event where
  step := CStep L E
  final := fun | .run .halted _ => True | _ => False
  ub := fun | .run .wrong _ => True | _ => False
  trap := fun | .run .trapped _ => True | _ => False
  fault := fun | .run .refused _ => True | _ => False

/-- The initial states of the whole program: a startup memory of linked
units that link (`Linked.WF`), with any arguments the host environment
can supply (`ProgArgs.OK`, C17 5.1.2.2.1p2) that fit in memory beside it
(`ArgsMem`). The whole-program behaviours are those of every such start:
the run is quantified over the arguments, which are not a constant. -/
def closedInit (L : Linked) (s : CState) : Prop :=
  L.WF ∧ ∃ m args, InitMem L m ∧ args.OK ∧ (∃ m₁ argv, ArgsMem m args m₁ argv) ∧ s = .start m args

end VerifiedCC.C
