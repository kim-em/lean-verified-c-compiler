/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.C.CallSpec

/-!
# The image guarantee of a function specification: its statements (#240)

PLAN.md, milestone 14, and `docs/design/IMAGE-CHECK.md`, section 4: a
proof `C.CImplements` of a C function about the units, in the C
semantics, carried to the linked, loaded image. This file states it for
an arbitrary compiler (`Main.Compiler`), as `Correctness.lean` states the
main theorems, which it leaves unchanged, and
`scripts/main-statements.txt` lists the statements. The proofs are later stages of #240: this file only
states them, and `scripts/main-unproved.txt` lists them as unproved.

## `ImageGuarantee`

`ImageGuarantee units foreign E L st s₀ specs` is about the image of the units
`units`, linked with the foreign components `foreign` into `L` with the
stack `st`, from the loaded state `s₀`, in the environment `E`, for the
function specifications `specs` (a specification for some of the units'
symbols). The source is the units as the link resolves them (`srcAt`),
and the interface is its `Open.ifaceOf`, as in `SafeAt`. For one initial source
state `c₀` that matches the image (`ImageStart`):

* every machine behaviour is permitted by a source behaviour from `c₀`
  through the boundary relation (`abiRel`), as in the safe-program
  corollary (`PermitsBy`: the same behaviour, or one that extends a
  trace prefix after which the environment broke its contract, or a
  stack-exhaustion fault after a trace chopped to a source prefix);
* for every machine behaviour and every call in (`X64Event.callIn`) on
  its trace, after the events `tp`, one of:
  - **(A)** the environment broke its contract no later than that call
    in (`EnvViolatedBy`): a source execution from `c₀` reaches a
    violation (`Beh.envBad`) after events that extend no further than
    the chop (`Chop`) of a machine prefix ending at or before the call
    in. Nothing is promised then. This
    includes a response that the contract permits in one outcome of its
    operations and forbids in another (`C.CImplementsFrom`, the
    permission is per outcome), a response the model classifies as the
    environment's violation (`C.EnvViolation`), and a call in to a
    definition outside the boundary relation's domain
    (`C.Event.callInUncovered`);
  - **(B)** a source call in, related to the machine's, from a waiting
    configuration `c` reachable from `c₀` by events that `tp` is
    chopped to, at which, for each symbol `sym` with a specification
    `spec` that the call in names at its address (`C.SymAddr`, in
    every outcome of its operations), the call is totally correct
    (`C.CallInTotal`): no undefined behaviour but the environment's
    placement fallback (`C.Step.envPlaceUB`, which premise (d),
    `NoEnvPlaceUB`, rules out for the image), no stuck state, no
    divergence under the environment-progress premise, and its
    returns, process ends and traps meet `spec`. With no call pending
    (`stk = []`, a call in from the top level), the call in names such a
    symbol: one with a specification (premise (c) of the statements
    asks it of the environment). The machine
    behaviour is `tp` followed by a behaviour `bt'`, which is permitted
    (`PermitsBy`) by a behaviour `bs` from `c` whose trace starts with
    that call in: the machine's continuation from the call in is
    related to the source's from `c`.

So a machine call in whose related source entry names a symbol `sym`
with a specification in `specs`, made without a violation first, has a
source witness for its entry, and the machine's
continuation is the witness's: a return of the machine that the match
reaches (`PermitsBy` matches only up to a later violation, if the
environment breaks its contract during the call) is related to a
return of the witness (its result, and the memory at the return,
`Abi.AbiMatch`'s `retOut` case: the snapshot's bytes), whose
specification `CallInTotal` gives. A predicate on source-only facts (block
identity, provenance, definedness) is about the witness, not something
the image's bytes show. What the environment successfully does with no
call pending, after the last return to it with no later call in, `exit`
or `abort`, is in no trace (an attempt the semantics classifies as the
environment's violation, such as an `envStep` with no call pending, is a
labelled step to `envWrong`, and its operations are on that violation
trace)
(restriction 10, docs/C-SEMANTICS.md; *What the traces cover*,
`Correctness.lean`).

## The statements

`ToImageStatement compile`: under the premises of the safe-program
corollary without its safety premise (`LinkedFrom`, the source link's
well-formedness, `Open.LinkLoaded` and footprint coverage), the intake
(`Intake`, as Theorem 2' asks), and

* (a) a proof `C.CImplements` for each specification;
* (b) startup: every pinned startup memory matching the image has
  defined static initialisers (`C.StartupOK` of `pin`), so no source
  start from the image is `.wrong`;
* (c) admission: at every waiting configuration reachable from a source
  start matching the image, every call in the environment's contract
  permits in some outcome of its operations (`C.ContractOK`) meets the
  precondition and the scalar admission condition (`C.CallAdmits`) of
  each specification whose symbol it names (`C.SymAddr`), and, with no
  call pending (the top level), names a symbol with a specification;
* (d) no reachable environment response takes the placement fallback
  (`C.EnvPlaceStep`, `C.Step.envPlaceUB`), which `C.CallInTotal`
  excuses and the safe-program corollary's `Sem.Safe` does not,

`ImageGuarantee` holds. `ToImageFromStatement compile` is its
invariant-relative form, for proofs `C.CImplementsFrom` relative to an
invariant `Inv`: in place of (a) it takes those proofs, that `Inv` holds
of every pinned startup memory matching the image, that the environment
keeps it (`EnvKeeps`: its labelled steps from a waiting configuration
to a waiting configuration keep `Inv`, and every outcome of the
operations of a call in that its contract permits in some outcome
satisfies it), and that every entry is specified (`EntriesSpecified`: every
permitted call in, a callback included, names a symbol with a
specification). `C.KeepsInv`, which the proofs give, covers a proved
invocation's yields and its own return; an unproved callback's return
could break `Inv` before a later entry, so this form, unlike
`ToImageStatement`, allows no callback into a function with no
specification.

The statements are at the C-level target `Target.x86_64_linux`, as
Theorem 2' is: the intake asks it (`Slice.targetName`).
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile

/-- A behaviour after the events `p`: `p` followed by `b`'s trace. -/
def prependBeh {ε : Type} (p : List ε) : Beh ε → Beh ε
  | .term t => .term (p ++ t)
  | .fault t => .fault (p ++ t)
  | .ub t => .ub (p ++ t)
  | .trap t => .trap (p ++ t)
  | .envBad t => .envBad (p ++ t)
  | .stuck t => .stuck (p ++ t)
  | .diverge t => .diverge (p ++ t)
  | .react t => .react (fun i => if h : i < p.length then p[i] else t (i - p.length))

/-- **The machine behaviour `bt` is permitted by the source behaviour `bs`
through `R`**, as the safe-program corollary (`SafeAt`) permits it: the
same behaviour (`Beh.SameBy`), or one that extends a trace prefix after
which the source's environment broke its contract, or a fault after a
trace chopped to a prefix of `bs`'s. -/
def PermitsBy {α ε : Type} (R : α → List ε → Prop) (bt : Beh α) (bs : Beh ε) : Prop :=
  bt.SameBy R bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy R tr) ∨
    ∃ tt tr, bt = .fault tt ∧ Chop R tt tr ∧ bs.HasPrefix tr

/-- **Case (A) of the image guarantee: the environment broke its
contract within the machine events `tq`**: a source execution from `c₀`
reaches a violation (`Beh.envBad`) after events that a chop of a prefix
of `tq` extends. -/
def EnvViolatedBy (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (E : C.EnvSpec) (L : Link.Linked) (st : Link.Linked.Stack)
    (c₀ : C.State × List C.Event) (tq : List Abi.X64Event) : Prop :=
  ∃ tr, Behaves (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ (.envBad tr) ∧
    ∃ tt ts, tt <+: tq ∧ Chop (abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st) tt ts ∧ tr <+: ts

/-- **The image guarantee** of the specifications `specs` for the units
`units` linked into `L`, loaded at `s₀`, in the environment `E`. See the
module documentation. -/
def ImageGuarantee (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (E : C.EnvSpec) (L : Link.Linked) (st : Link.Linked.Stack)
    (s₀ : MachineState) (specs : C.Sym → Option C.CallSpec) : Prop :=
  ∃ c₀, ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀ ∧
    (∀ bt, Behaves (Open.lts (Open.image L st (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))))) (Open.init s₀) bt →
      ∃ bs, Behaves (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ bs ∧
        PermitsBy (abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st) bt bs) ∧
    ∀ bt, Behaves (Open.lts (Open.image L st (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))))) (Open.init s₀) bt →
      ∀ tp pc d lo top ops, bt.HasPrefix (tp ++ [.callIn pc d lo top ops]) →
        EnvViolatedBy units foreign E L st c₀ (tp ++ [.callIn pc d lo top ops]) ∨
        ∃ ts c stk m fa args ops' lo' top' bt' bs,
          Chop (abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st) tp ts ∧
          Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ ts c ∧ c.1 = .wait stk m ∧
          abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st (.callIn pc d lo top ops) [.callIn fa args ops' lo' top'] ∧
          (∀ sym spec, specs sym = some spec → C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' sym fa →
            C.CallInTotal (srcAt Target.x86_64_linux units foreign) E spec stk m c.2 fa args ops' lo' top') ∧
          (stk = [] → ∃ sym spec, specs sym = some spec ∧
            C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' sym fa) ∧
          bt = prependBeh tp bt' ∧
          Behaves (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c bs ∧
          bs.HasPrefix [.callIn fa args ops' lo' top'] ∧
          PermitsBy (abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st) bt' bs

/-- **Premise (b), startup**: every startup memory matching the image
(`ImageMem`) has defined static initialisers under the image's placement
(`C.StartupOK` of the pinned memory, `pin`), so no source start matching
the image is `.wrong` (`ImageStart`). -/
def StartupDefined (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (L : Link.Linked) (s₀ : MachineState) : Prop :=
  ∀ m, C.InitMem (srcAt Target.x86_64_linux units foreign) m → ImageMem units (srcAt Target.x86_64_linux units foreign) L s₀ m →
    C.StartupOK (srcAt Target.x86_64_linux units foreign) (pin units (srcAt Target.x86_64_linux units foreign) L m)

/-- A waiting configuration `(.wait stk m, log)` of the source, reachable
from a source start matching the image, at which the environment's
contract permits the call in `.callIn fa args ops lo top` in some
outcome of its operations (`C.ContractOK`, the check the `callIn` steps
make). -/
def PermittedCallIn (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (stk : List C.Frame) (m : C.Mem) (log : List C.Event) (fa : Nat) (args : List C.AbiVal) (ops : List C.EnvOp)
    (lo top : Nat) : Prop :=
  ∃ c₀, ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀ ∧
    Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ log (.wait stk m, log) ∧ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      C.ContractOK (srcAt Target.x86_64_linux units foreign) E log m₁ stk (.callIn fa args ops lo top)

/-- **Premise (c), admission**: every permitted call in
(`PermittedCallIn`) meets the precondition and the scalar admission
condition (`C.CallAdmits`) of each specification whose symbol it names
at its address (`C.SymAddr`); and every one at the top level (no call
pending) names a symbol with a specification. -/
def Admits (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec) : Prop :=
  ∀ stk m log fa args ops lo top, PermittedCallIn units foreign E L s₀ stk m log fa args ops lo top →
    (∀ sym spec, specs sym = some spec → C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops sym fa →
      spec.pre ⟨C.Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ ∧
        C.CallAdmits (srcAt Target.x86_64_linux units foreign) E m fa args ops) ∧
    (stk = [] → ∃ sym spec, specs sym = some spec ∧ C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops sym fa)

/-- **Premise (d)**: no step of a source execution from a start matching
the image is the environment's placement fallback (`C.EnvPlaceStep`, a
step to undefined behaviour, `C.Step.envPlaceUB`). -/
def NoEnvPlaceUB (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState) : Prop :=
  ∀ c₀ t c l c', ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀ →
    Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ t c →
    (C.openLTS (srcAt Target.x86_64_linux units foreign) E).step c l c' →
    (C.openLTS (srcAt Target.x86_64_linux units foreign) E).ub c' → ¬ C.EnvPlaceStep E c l

/-- **`CImplements.toImage`, its statement** (#240). See the module
documentation. -/
def ToImageStatement (compile : Compiler) : Prop :=
  ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (commons : List (Label × Nat)) (foreign : List Link.Component) (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec),
    LinkedFrom compile units bases commons foreign envRet L prof → (srcAt Target.x86_64_linux units foreign).WF →
    let F := Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    (∀ sym spec, specs sym = some spec → C.CImplements (srcAt Target.x86_64_linux units foreign) E sym spec) →
    StartupDefined units foreign L s₀ → Admits units foreign E L s₀ specs → NoEnvPlaceUB units foreign E L s₀ →
    ImageGuarantee units foreign E L st s₀ specs

/-- **The environment keeps the invariant `Inv`**: at every waiting
configuration reachable from a source start matching the image whose
memory satisfies `Inv`, every labelled step to a waiting configuration
(an `envStep`, the steps of a pending `asm` block) keeps it (a silent
idle step keeps the memory as it is; a step that leaves the waiting
configuration, an `extRet` or a call in, is outside this clause), and
every outcome of the operations of a call in that the contract permits
in at least one outcome (`C.ContractOK`) satisfies it, before the call's
arguments are decoded and bound. -/
def EnvKeeps (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (Inv : C.Mem → Prop) : Prop :=
  ∀ c₀ stk m log, ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀ →
    Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ log (.wait stk m, log) → Inv m →
    (∀ ev c', (C.openLTS (srcAt Target.x86_64_linux units foreign) E).step (.wait stk m, log) (some ev) c' →
      ∀ stk' m', c'.1 = .wait stk' m' → Inv m') ∧
    ∀ fa args ops lo top m₁,
      (∃ m₂, m.EnvOps (E.area log) ops m₂ ∧
        C.ContractOK (srcAt Target.x86_64_linux units foreign) E log m₂ stk (.callIn fa args ops lo top)) →
      m.EnvOps (E.area log) ops m₁ → Inv m₁

/-- **Every entry is specified**: every permitted call in
(`PermittedCallIn`), from the top level or a callback (any stack), names
a symbol with a specification at its address (`C.SymAddr`). The
invariant-relative form asks it: only then does `C.KeepsInv`, which the
proofs give, cover every return to the environment, an unproved
callback's return being one that may break `Inv`. -/
def EntriesSpecified (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec) : Prop :=
  ∀ stk m log fa args ops lo top, PermittedCallIn units foreign E L s₀ stk m log fa args ops lo top →
    ∃ sym spec, specs sym = some spec ∧ C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops sym fa

/-- **The invariant-relative form of `CImplements.toImage`, its
statement**: as `ToImageStatement`, for proofs `C.CImplementsFrom`
relative to the invariant `Inv`, which every pinned startup memory
matching the image satisfies and the environment keeps (`EnvKeeps`),
where every contract-permitted source call in from a reachable waiting
configuration, callbacks included, names a symbol with a specification
(`EntriesSpecified`). -/
def ToImageFromStatement (compile : Compiler) : Prop :=
  ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (commons : List (Label × Nat)) (foreign : List Link.Component) (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec) (Inv : C.Mem → Prop),
    LinkedFrom compile units bases commons foreign envRet L prof → (srcAt Target.x86_64_linux units foreign).WF →
    let F := Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    (∀ sym spec, specs sym = some spec → C.CImplementsFrom (srcAt Target.x86_64_linux units foreign) E Inv sym spec) →
    (∀ m, C.InitMem (srcAt Target.x86_64_linux units foreign) m → ImageMem units (srcAt Target.x86_64_linux units foreign) L s₀ m →
      Inv (pin units (srcAt Target.x86_64_linux units foreign) L m)) →
    EnvKeeps units foreign E L s₀ Inv → EntriesSpecified units foreign E L s₀ specs →
    StartupDefined units foreign L s₀ → Admits units foreign E L s₀ specs → NoEnvPlaceUB units foreign E L s₀ →
    ImageGuarantee units foreign E L st s₀ specs

end VerifiedCC.Main
